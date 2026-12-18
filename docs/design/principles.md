# Principles (agreed 2026-12-17)

- **Oracles are untrusted.** Every answer comes with a certificate that Lean's
  kernel checks. A wrong or malicious oracle can only make a tactic fail, never
  prove something false.
- **Backend-neutral.** Angreal holds the protocol and the generic tactics. Each
  backend brings its own Lean library when its certificates cite its own
  theorems; that library depends on Angreal, never the reverse. Angreal imports
  nothing from any backend.
- **Out of process by default.** Oracles run as a local process speaking the
  protocol over standard input and output (persistent, started once per Lean
  session), or as a web server over HTTP. In-process linking through Lean's FFI
  is an optional later fast path, only if measurements show the round trip
  matters. A crashed oracle is a failed tactic, not a crashed editor.
- **Local first.** Network oracles are opt-in: nothing leaves the machine unless
  the user enables it for that oracle. Sending a goal to a server discloses it.
- **Proofs don't need the oracle.** Like `polyrith`'s "Try this", a tactic
  writes the certificate into the source, so a finished file builds with no
  oracle installed and no network. Checked certificates are cached by canonical goal and oracle name, so a hit does
  not need to contact the oracle for its version.
- **Versioned protocol from the first byte.**
- **Second backend early.** The protocol is proved general by a second backend
  (a local Sage install is the natural one) before Angreal is offered to anyone.

## First version

- The protocol spec.
- A local replacement for `polyrith`: polynomial identities and ideal
  membership through `linear_combination` certificates, backed by Verin.
- Lean v4.36.0 and Mathlib `fc4f59e` (the same pins as Verin).

## Later certificate kinds

Antiderivatives (checked by differentiating), factorizations (multiplied back),
gcds with Bézout cofactors, matrix inverses, limits.
