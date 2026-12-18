# Angreal

Angreal connects Lean to outside computational oracles: computer algebra
systems, solvers, and services. The oracle proposes a certificate; Lean checks
it. A certificate copied into a finished proof does not need the oracle.

## Local polynomial reasoning

```lean
import Angreal
import Mathlib.Algebra.Field.Rat

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by
  angreal only [h]

example {R : Type*} [CommRing R] (x : R) : x - 1 ∣ x^3 - 1 := by angreal
example {R : Type*} [CommRing R] (x : R) : IsCoprime x (x^2 + 1) := by angreal
```

The first example closes the goal and suggests `linear_combination (x) * h`. Apply that
suggestion to make the proof independent of Angreal's oracle. Plain `angreal`
uses the local equality hypotheses of the goal's ring type; `only [...]`
selects hypotheses or other equality proofs explicitly. For divisibility,
Angreal finds a quotient; for `IsCoprime`, it finds Bézout coefficients.
For example, the last proof can be replaced by
`(refine ⟨-1 * x, 1, ?_⟩; symm; linear_combination)`.

The v0 backend contract is [Angreal protocol v0](docs/design/protocol.md).
It searches for ideal membership over the rationals and checks the resulting
linear combination in the actual Lean ring. It does not search for a power of
the goal, use inequalities as generators, or perform division in an arbitrary
ring. A failed search does not prove non-membership.

## Build and run

Install [Lean via Elan](https://lean-lang.org/install/) and use the
repository's pinned toolchain (Lean 4.36.0 and Mathlib `fc4f59e`). From a
fresh checkout:

```sh
lake exe cache get
lake build
```

[Verin](docs/verin.md) is the default and reference oracle. Install its
`verin-oracle` executable on the PATH seen by Lake and your editor. For
example, from the root of a Verin checkout with Rust installed:

```sh
cargo install --path crates/oracle --bin verin-oracle
```

Make sure Cargo's bin directory is on PATH. No Lean option is needed.
Run `just test-verin` in Angreal for an uncached integration check.

To use [SageMath](https://www.sagemath.org/) instead, put `sage` on PATH and
select the bundled adapter:

```lean
set_option angreal.oracle "sage"
```

It runs with `sage -python` and uses SageMath's `psutil` dependency to monitor
memory. `just test` requires both oracles. There is no automatic fallback.
For another backend, set `angreal.oracle` to its handshake name and
`angreal.oracleCommand` to its executable (not a shell command). An explicit
command also overrides discovery for either built-in choice.

Lean reuses the protocol session until it fails, the configuration changes,
or the session ends. `angreal.handshakeTimeoutMs` bounds startup and the
handshake (30 seconds, including an initial Sage warm-up);
`angreal.timeoutMs` bounds each request (10 seconds).
The bundled Sage oracle keeps a worker warm and gives each request its own
budget: 7 CPU seconds, 8 wall seconds and 512 MiB of worker resident memory
by default. The oracle discards a worker that exceeds its limits. Override
these with `ANGREAL_SAGE_CPU_SECONDS`, `ANGREAL_SAGE_WALL_SECONDS` and
`ANGREAL_SAGE_MEMORY_MIB` in the environment that starts Lean. The wall
limit may be fractional; the CPU and memory limits are positive integers.
Set the oracle's wall limit below the client's request timeout to receive
its resource-limit diagnostic rather than a transport timeout.

Angreal requires a Lake workspace owning the file. The oracle runs in that
workspace, and successful certificates are cached under its `.lake/angreal`,
keyed by canonical request and oracle name. A fully cached file needs no
oracle. Lean checks every hit again. If a hit fails for the current goal,
Angreal asks the oracle once and only replaces the entry if the new certificate
checks. Disable caching with `set_option angreal.cache false`.

The spec also defines HTTP POST. The v0 Lean client has no HTTP client: if
`angreal.httpUrl` is set, it refuses unless `angreal.allowInternet` is enabled,
and then reports that HTTP is not implemented. It never sends a network
request.

## Relation to polyrith

Like `polyrith`, Angreal offers a `linear_combination` proof that Lean checks
and that you can keep in your source. Angreal adds local SageMath and Verin
backends, a cache of rechecked certificates, and an open protocol: any local
oracle that implements it can answer requests. No hosted service is required.

## License

Apache License 2.0. See [LICENSE](LICENSE).
