/-
`math.Round`'s spec.
-/
module

public import Perennial.Proof.math.Base
public import Perennial.Golang.Theory.FloatInt

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ieee754

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

/-- `math.Round(x)`: `x` rounded to the nearest integer, halves away from zero
(`FloatValue.roundAway`: `±⌊|x| + 1/2⌋`, the sign kept, `Round(-0.4) = -0`; `±∞` and NaN stay). -/
abbrev math.Round.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Round)) (Val #x))
    {{ (y : w64), RET #y; ⌜binary64.decode y = (binary64.decode x).roundAway⌝ }}

end spec

end Perennial
