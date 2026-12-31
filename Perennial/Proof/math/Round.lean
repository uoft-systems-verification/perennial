/-
The proof of `math.Round`.
-/
module

public import Perennial.Spec.math.Round
public import Perennial.Spec.math.Float64bits
public import Perennial.Spec.math.Float64frombits

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode ieee754

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

theorem math.Round.wp_proof
    (wp_Float64bits : math.Float64bits.spec (GF := GF) (hG := hG))
    (wp_Float64frombits : math.Float64frombits.spec (GF := GF) (hG := hG)) :
    math.Round.spec (GF := GF) (hG := hG) := fun x => by
  wp_start
  wp_auto
  wp_apply wp_Float64bits
  wp_if_destruct <;> wp_if_destruct
  all_goals
    wp_apply wp_Float64frombits
    iapply HΦ
    ipureintro
    rename_i hb
    simp only [uint.Z, ← BitVec.toNat_inj, exp_field, show (W64 1022).toNat = 1022 by rfl,
      show (W64 1023).toNat = 1023 by rfl, show (W64 1075).toNat = 1075 by rfl] at hb Hif
  · exact decode_round_one x Hif
  · exact decode_round_zero x (by omega)
  · exact decode_round_middle x (by omega) (by omega)
  · exact decode_round_large x (by omega)

end proof

end Perennial
