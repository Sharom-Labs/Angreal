# Verin and Angreal

**Default to `verin-oracle` on PATH.** Verin is the reference implementation,
not a trusted library. Start it only on a cache miss or failed replay. Keep
`angreal.oracleCommand` as an explicit override and `angreal.oracle "sage"`
as a supported alternative, never a silent fallback. No network discovery,
checkout assumptions or Verin imports. A missing executable should name the
binary, PATH and the override. The Rust package rename from `cedar-oracle` to
`verin-oracle` changes neither the binary nor the `verin` handshake name.

**One specification, several goals.** Angreal owns [angreal/0](design/protocol.md).
Verin implements it and should link here rather than maintain a second schema.
Negotiate new certificate kinds by capability; bump the protocol for incompatible
changes. A new Lean goal need not mean a new wire kind. Verin's only advertised
capability today is `ideal_membership`: `membership::solve` composes reduction
quotients with Gröbner cofactors in original input order. Use those same answers
for two more goals, with the distinguished generators first:

- `a ∣ b`: write `b = q*a` modulo selected equations. Return `q` as witness.
- `IsCoprime a b`: write `1 = u*a + v*b` modulo the equations. Return `u,v`.
  This is a unit-ideal witness, stronger than having no common factor in general.

In each case Lean checks the residual equality with `linear_combination` in
the actual carrier. A rational quotient need not work over the integers.
Identical polynomial requests can share a cache entry because replay constructs
the particular goal's proof anew. Suggest ordinary Mathlib proofs, not calls to
an oracle. Never accept proof text, an evidence label, or a successful search
as proof. Backend-specific lemmas belong in a library depending on Angreal.

## Priority for Lean users

Verin's `docs/design/certification.md` and `docs/design/trust-inventory.md`
describe a **larger** internal vocabulary than its oracle exposes. In order:

| Goal | Oracle today | What to check |
|---|---|---|
| Equality from polynomial equations (existing) | yes | Linear combination. Unconditional expansion and supplied factorization equalities already work; `ring` usually suffices. |
| Divisibility / factor witness | yes | Discover the missing factor, multiply back. No irreducibility or completeness claim. |
| Bézout / `IsCoprime` | yes | Discover both coefficients. A normalized gcd would also require divisibility and normalization; not yet exposed. |
| Matrix inverse or linear system witness | no | Dimensions and exact products; useful for explicit finite matrices. |
| Antiderivative witness | no | Prove `HasDerivAt` with domain and branch conditions, not just formal simplification. |
| Real root isolation | no | Endpoints, count, order and uniqueness; complex boxes need separate counting proofs. |
| Minimal polynomial | no | Annihilation, monicity and irreducibility, not just an equation satisfied by the value. |

**Integration contract.** Verin's gate should build `--bin verin-oracle`, put
its binary directory first on PATH and run Angreal's uncached `Tests/Verin.lean`
through Lake in a pinned Angreal checkout. Test the real handshake, search,
decoding and proof replay together, not a second Rust transcription of the
schema. Keep the same test in Angreal's suite. The gate hookup can land after
the crate rename; neither new goal requires a Rust change.
