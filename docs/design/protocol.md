# Angreal protocol v0

An oracle proposes a certificate. The client must check it, including on cache
hits. `ok` does not establish any mathematical fact by itself.

## Framing and session

Every message is one UTF-8 JSON object with `protocol: "angreal/0"`, `type`,
and `id`. The ID is a client-chosen string, echoed unchanged in the response.
Missing fields, unknown protocol versions, wrong IDs/types, and malformed JSON
are protocol failures. Receivers may ignore unknown object fields. JSON object
order and whitespace are immaterial; duplicate keys must not be sent.

For a local child, the first byte starts the first JSON object: no banner or
BOM. Terminate each object with LF, flush promptly, and use stderr for logs.
The client starts with `hello`, waits for `hello_result`, then sends requests one
at a time. Each request has exactly one terminal response; unsolicited messages
are not allowed. Reuse the child for the session. Close stdin to end an idle
session; after EOF or a protocol failure the next exchange needs a new child
and handshake. A client may die mid-request without terminating the child, so
an oracle must exit promptly when its stdin hangs up, abandoning any
computation in progress, and should bound its own resource use.

For HTTP, POST the same JSON object to the configured endpoint with
`Content-Type: application/json`. A successful exchange has status 200 and one
JSON object as its body (trailing LF optional). Perform the same handshake;
the server should not require affinity to the connection used for `hello`.
An HTTP status other than 200 is a transport failure. Network use is opt-in
per endpoint; enabling one endpoint must not authorize redirects to another.

```json
{"protocol":"angreal/0","type":"hello","id":"0"}
{"protocol":"angreal/0","type":"hello_result","id":"0","oracle":{"name":"sage","version":"1+sage-10.8","capabilities":["ideal_membership"]}}
```

The name identifies the backend; the version is an opaque nonempty string,
changed when its answers or certificate encoding change. Capabilities are
certificate-kind strings. A client must not request an unadvertised kind.

## Ideal membership over ℚ

The request has `type: "request"`, `kind: "ideal_membership"`, and `input`
containing `variables` (the number of indeterminates), `hypotheses` (an ordered
list of polynomials), and `goal` (one polynomial). Each equality is represented
by its left side minus its right side. Atoms are numbered `0` through
`variables - 1`; their Lean syntax does not leave the client.

A polynomial is an array of terms. A term is `[coefficient, powers]`, where
`coefficient` is a nonzero rational string (e.g. `"-4"`, `"3/7"`). Use reduced
fractions with a positive denominator, no leading zeros or plus sign, and omit
`/1`. `powers` is an array of `[index, exponent]` pairs with strictly increasing
indices and positive integral exponents; `[]` denotes the constant monomial.
Order terms by ascending lexicographic order of their **sparse** `powers`
arrays (compare index, then exponent, shorter prefix first). Combine duplicate
monomials and omit zero coefficients. The zero polynomial is `[]`. Counts,
indices and exponents are JSON integers in `[0, 2^53 - 1]`, written in plain
decimal with no fraction or exponent; implementations may impose smaller bounds.
Coefficients need not fit any machine integer, but receivers may bound their
length (the v0 Lean client and Sage oracle accept at most 4096 characters).

The successful response has `type: "response"`, the echoed `kind`,
`status: "ok"`, and `certificate: {"cofactors": [...]}`. Supply one polynomial
per hypothesis, in input order, even if the coefficient is zero. They certify
`goal = Σ cofactors[i] * hypotheses[i]`. With zero hypotheses the sum is zero.

```json
{"protocol":"angreal/0","type":"request","id":"1","kind":"ideal_membership","input":{"variables":1,"hypotheses":[[["1",[[0,1]]]]],"goal":[["1",[[0,2]]]]}}
{"protocol":"angreal/0","type":"response","id":"1","kind":"ideal_membership","status":"ok","certificate":{"cofactors":[[["1",[[0,1]]]]]}}
```

Lean may reject a rational-field certificate in a ring where its denominators
cannot be interpreted faithfully. The client does not turn a rational identity
into a theorem about an arbitrary ring without Lean checking that step.

### Lean goal encodings

The following goals share that certificate kind. Let `H` be the selected
left-minus-right equations, in order, and `c` their returned cofactors.
Prepend the indicated generators **without** dropping zeros or duplicates.

| Lean target | `hypotheses` | `goal` | `cofactors` | Residual proved in Lean |
|---|---|---|---|---|
| `l = r` | `H` | `l - r` | `c` | `l - r = Σ cᵢ Hᵢ` |
| `a ∣ b` | `[a] ++ H` | `b` | `[q] ++ c` | `b - a*q = Σ cᵢ Hᵢ` |
| `IsCoprime a b` | `[a,b] ++ H` | `1` | `[u,v] ++ c` | `1 - (u*a + v*b) = Σ cᵢ Hᵢ` |

These are not three capabilities. The server need not know which cofactors
are existential witnesses. The client supplies them in the original target
and proves the remaining equality, reversing the Bézout equality first.
Neither a normalized gcd nor a complete factorization is implied.

## Failures, cancellation, and caching

A request that did not find a certificate returns `status: "not_found"` and
may include `message`. An oracle error returns `status: "error"` and
`error: {"code": "invalid_input", "message": "..."}` (other codes include
`unsupported`, `resource_limit`, and `internal`). Both use `type: "response"`
and echo `kind`; neither carries a certificate. A malformed payload in a valid
request envelope may receive a correlated error without closing the session.
If a frame or its envelope cannot be read reliably, the oracle must close the
session; it may first send a best-effort error diagnostic. Use an empty `id`
or `kind` where the field cannot be recovered. Such a diagnostic is not a
correlated response and the client must discard the connection. A failed hello
may return `type: "hello_result"` with the same `error` shape instead of `oracle`.
`not_found` does not certify non-membership. Error text is diagnostic, not code.

Clients set local deadlines for hello and request. On timeout or cancellation,
close the HTTP request, or terminate and discard the local child rather than
reuse a stream with a response still outstanding. No separate cancel message
or remote cancellation guarantee is defined in v0. A later tactic can start a
new child. Implementations may bound message size and computation. Cache
successful certificates by protocol, kind, canonical input hash (excluding
`id`), and oracle name; a client may consult its cache before starting an
oracle, so the key need not include the version, which it learns only from the
handshake. Revalidate cached certificates in Lean, just like fresh ones, and
bypass an entry that fails for this goal, asking the oracle again. Replace it
only if the new certificate checks: another carrier or reader may still rely
on it. Do not cache transport errors.

New kinds can use the same envelope with their own `input` and `certificate`
schemas: for example witnesses (antiderivatives, roots), counterexamples, and
factorization. None is defined by v0.
