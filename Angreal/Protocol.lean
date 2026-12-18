module

public import Lean.Data.Json

public section

namespace Angreal
open Lean

def protocol := "angreal/0"
def idealMembership := "ideal_membership"
def maxFrame := 1024 * 1024
/-- Longest JSON number token accepted; `2^53 - 1` has 16 digits. -/
def maxNumeral := 20
/-- Longest rational coefficient string accepted (the Sage oracle's input bound). -/
def maxCoefficient := 4096

/-- Lean's JSON parser expands `1e100000` into a 100000-digit integer, and both it
and `String.toInt?` read long digit runs in quadratic time. That work runs after
the oracle deadline and cannot be cancelled. Protocol numbers are small integers,
so refuse exponents and long numerals before parsing. -/
def checkNumbers (bytes : ByteArray) : Except String Unit := do
  let mut inString := false
  let mut escaped := false
  let mut run := 0
  for byte in bytes do
    if inString then
      if escaped then escaped := false
      else if byte == 92 then escaped := true
      else if byte == 34 then inString := false
    else if byte == 34 then
      inString := true
      run := 0
    else if (48 ≤ byte && byte ≤ 57) || byte == 45 || byte == 46 then
      run := run + 1
      if run > maxNumeral then throw s!"JSON number exceeds {maxNumeral} characters"
    else if (byte == 101 || byte == 69) && run > 0 then
      throw "JSON number exponents are not supported"
    else
      run := 0

/-- Parse one frame or cache entry after bounding the cost of its numbers. -/
def parseFrame (bytes : ByteArray) : Except String Json := do
  checkNumbers bytes
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8"
  Json.parse text

def envelope (type id : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("protocol", toJson protocol), ("type", toJson type), ("id", toJson id)] ++ fields)

def field (object : Json) (key : String) : Except String Json := object.getObjVal? key

def stringField (object : Json) (key : String) : Except String String := do
  (← field object key).getStr?

def checkEnvelope (message : Json) (type id : String) : Except String Unit := do
  unless (← stringField message "protocol") == protocol do throw "wrong protocol version"
  unless (← stringField message "type") == type do throw "unexpected response type"
  unless (← stringField message "id") == id do throw "uncorrelated response ID"

structure OracleIdentity where
  name : String
  version : String

def parseHello (message : Json) (expectedName : String) : Except String OracleIdentity := do
  checkEnvelope message "hello_result" "0"
  if let .ok error := field message "error" then
    throw s!"handshake refused: {← stringField error "message"}"
  let oracle ← field message "oracle"
  let name ← stringField oracle "name"
  let version ← stringField oracle "version"
  unless name == expectedName do throw s!"expected oracle '{expectedName}', got '{name}'"
  unless !version.isEmpty do throw "empty oracle version"
  let capabilities ← (← field oracle "capabilities").getArr?
  let kinds ← capabilities.mapM Json.getStr?
  unless kinds.contains idealMembership do throw s!"oracle does not support {idealMembership}"
  return ⟨name, version⟩

inductive Answer where
  | certificate (value : Json)
  | rejected (diagnostic : String)

def parseAnswer (message : Json) (id : String) : Except String Answer := do
  checkEnvelope message "response" id
  unless (← stringField message "kind") == idealMembership do throw "unexpected response kind"
  match ← stringField message "status" with
  | "ok" => return .certificate (← field message "certificate")
  | "not_found" => return .rejected s!"no certificate found: {(stringField message "message").toOption.getD "ideal membership not established"}"
  | "error" =>
    let error ← field message "error"
    return .rejected s!"oracle error ({← stringField error "code"}): {← stringField error "message"}"
  | _ => throw "unknown response status"

abbrev Powers := Array (Nat × Nat)
structure Term where
  coefficient : Rat
  powers : Powers
abbrev Polynomial := Array Term

def powersLess (a b : Powers) : Bool := Id.run do
  for i in [:min a.size b.size] do
    let (j, e) := a[i]!
    let (k, f) := b[i]!
    if j != k then return j < k
    if e != f then return e < f
  return a.size < b.size

def polynomialJson (polynomial : Polynomial) : Json :=
  .arr <| (polynomial.qsort fun a b => powersLess a.powers b.powers).map fun term =>
    .arr #[toJson (toString term.coefficient),
      .arr (term.powers.map fun (index, exponent) => .arr #[toJson index, toJson exponent])]

def inputJson (variables : Nat) (hypotheses : Array Polynomial) (goal : Polynomial) : Json :=
  Json.mkObj [("variables", toJson variables), ("hypotheses", .arr (hypotheses.map polynomialJson)),
    ("goal", polynomialJson goal)]

private def parseRational (value : Json) : Except String Rat := do
  let raw ← value.getStr?
  unless raw.utf8ByteSize ≤ maxCoefficient do
    throw s!"rational coefficient exceeds {maxCoefficient} characters"
  let (num, den) ← match raw.splitOn "/" with
    | [n] => pure (n, "1")
    | [n, d] => pure (n, d)
    | _ => throw "invalid rational coefficient"
  let some n := num.toInt? | throw "invalid rational numerator"
  let some d := den.toNat? | throw "invalid rational denominator"
  if h : d ≠ 0 then
    let value := Rat.normalize n d h
    unless n != 0 && toString value == raw do throw "noncanonical rational coefficient"
    return value
  else throw "zero rational denominator"

private def parsePolynomial (variables : Nat) (value : Json) : Except String Polynomial := do
  let mut terms : Polynomial := #[]
  for raw in ← value.getArr? do
    let #[coefficient, powers] ← raw.getArr? | throw "expected [coefficient, powers]"
    let coefficient ← parseRational coefficient
    let mut decoded : Powers := #[]
    for rawPower in ← powers.getArr? do
      let #[index, exponent] ← rawPower.getArr? | throw "expected [index, exponent]"
      let index ← index.getNat?
      let exponent ← exponent.getNat?
      unless index < variables && exponent > 0 && exponent < 2^53 do
        throw "invalid variable index or exponent"
      if let some (previous, _) := decoded.back? then
        unless previous < index do throw "monomial indices are not strictly increasing"
      decoded := decoded.push (index, exponent)
    if let some previous := terms.back? then
      unless powersLess previous.powers decoded do throw "polynomial terms are not in canonical order"
    terms := terms.push ⟨coefficient, decoded⟩
  return terms

def parseCertificate (variables hypotheses : Nat) (value : Json) : Except String (Array Polynomial) := do
  let cofactors ← (← field value "cofactors").getArr?
  unless cofactors.size == hypotheses do throw "expected one cofactor per hypothesis"
  cofactors.mapM (parsePolynomial variables)

end Angreal
