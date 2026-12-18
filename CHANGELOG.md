# Changelog

## Unreleased

- Default to `verin-oracle` on PATH. Set `angreal.oracle "sage"` to keep
  using the bundled Sage adapter.
- `angreal` also finds and checks quotients for divisibility and Bézout
  coefficients for `IsCoprime`, using the same `angreal/0` certificate.

## 0.1.0

- `angreal` and `angreal only [...]` ask a local SageMath or Verin oracle for
  an ideal-membership certificate and suggest a checked Lean proof.
- Open `angreal/0` protocol for compatible local oracles; no network requests
  from the Lean client.
- Workspace-local cache, with Lean replay on every hit and replacement only
  after the new certificate checks.
- Request deadlines and Sage worker memory limits, with correlated errors for
  resource exhaustion and prompt cleanup when the client disconnects.
