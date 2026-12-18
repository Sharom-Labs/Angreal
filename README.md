# Angreal

Angreal connects Lean to outside computational oracles: computer algebra
systems, solvers, and services. The oracle proposes a certificate; Lean checks
it. A certificate copied into a finished proof does not need the oracle.

## Local polynomial reasoning

```lean
import Angreal
import Mathlib.Algebra.Field.Rat

set_option angreal.oracle "sage"

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by
  angreal only [h]
```

This closes the goal and suggests `linear_combination (x) * h`. Apply that
suggestion to make the proof independent of Angreal's oracle. Plain `angreal`
uses the local equality hypotheses of the goal's ring type; `only [...]`
selects hypotheses or other equality proofs explicitly.

The v0 backend contract is [Angreal protocol v0](docs/design/protocol.md).
It searches for ideal membership over the rationals and checks the resulting
linear combination in the actual Lean ring. It does not search for a power of
the goal, use inequalities as generators, or perform division in an arbitrary
ring. A failed search does not prove non-membership.

## Build and run

The package pins Lean 4.36.0 and Mathlib `fc4f59e`. For the local shared,
prebuilt Mathlib checkout used for development, create the symlink once:

```sh
mkdir -p .lake
ln -s ~/ws/cedar/lean-rules/lean/.lake/packages .lake/packages
just build
just test
```

The default Sage launcher uses `/usr/local/bin/sage -python` and the bundled
`oracles/sage/oracle.py`. It starts only when a tactic requests a certificate.
For a different backend, select the handshake name and an executable (not a
shell command):

```lean
set_option angreal.oracle "verin"
set_option angreal.oracleCommand "/absolute/path/to/verin-oracle"
```

Lean reuses the child across calls until it fails, the configuration changes,
or the session ends. `angreal.handshakeTimeoutMs` bounds starting the oracle
and its handshake (30 seconds by default); `angreal.timeoutMs` bounds each
request (10 seconds). Successful certificates are cached under `.lake/angreal`
in the Lake workspace that owns the file (also the oracle's working directory),
keyed by canonical request and oracle name.
The cache is read before any oracle starts, so a fully cached file needs no
oracle. Cache hits are checked again; a hit that Lean rejects is dropped and
requested from the oracle once. Disable caching with
`set_option angreal.cache false`.

The spec also defines HTTP POST. The v0 Lean client has no HTTP client: if
`angreal.httpUrl` is set, it refuses unless `angreal.allowInternet` is enabled,
and then reports that HTTP is not implemented. It never sends a network
request.
