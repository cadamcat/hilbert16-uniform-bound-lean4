import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-! # The array of a packet vanishing on real targets

The first-leaf limit reads every fixed nearby ordinary input along a
subsequence of the packet's own free inputs. Eventual vanishing there
forces its first paired coefficient to be the zero germ.
Source: `03-separation.tex:222–253,1118–1218`, `04-calculus.tex:607–615`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- If the real function vanishes eventually at each nearby fixed
ordinary input along the chosen free inputs, its paired array vanishes. -/
theorem array_isZero_of_real_zero_on_target_tail (D : PacketData C)
    (zero : ∀ᶠ t in 𝓝 b, ∀ᶠ q in atTop,
      C.realFunction (Fin.append t (packetFreeInput (D.regime.point q))) = 0) :
    C.tree.array.IsZero := by
  by_contra nonzero
  obtain ⟨ν, hit, _, sides, plan⟩ := realLeadingSeparation D nonzero
  obtain ⟨R, _, _, limits⟩ := plan (Hilbert16.RootTargets.rootRequest D)
  let O := C.coefficient true (exponentCoordinates m ν)
  have vanishes : ∀ᶠ t : Space n in 𝓝 b, O.value (complexify t) = 0 := by
    filter_upwards [zero, Target.nearby C D.regime R] with t zeroAt targets
    obtain ⟨s, strict, T, points⟩ := targets
    have actual (q : ℕ) : T.actualValue q = C.realFunction (T.point q) := by
      let v := C.realCentral (T.point q) (T.point_admissible q)
      have mark : C.central.tag (T.central q).representative = C.central.tag v.representative :=
        (T.central q).same_lift.trans ((T.lift_real q).trans v.same_lift.symm)
      exact (C.central.overlap (T.central q).representative v.representative mark
        ⟨(T.central q).contains, v.contains⟩).trans (C.realFunction_identity _ (T.point_admissible q))
    have constant (q : ℕ) : T.coefficientValue ν q = O.value (complexify t) := by
      simp only [PacketTargets.coefficientValue, points, Fin.append_left, O]
      rfl
    have values : (fun q => T.normalizedValue ν q - T.coefficientValue ν q) =ᶠ[atTop]
        (fun _ : ℕ => - O.value (complexify t)) := by
      filter_upwards [strict.tendsto_atTop.eventually zeroAt] with q hq
      simp only [PacketTargets.normalizedValue, actual, points, hq, mul_zero, constant, zero_sub]
    have limit : Tendsto (fun _ : ℕ => - O.value (complexify t)) atTop (𝓝 0) :=
      (limits T).congr' values
    exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds limit)
  have coeff : (C.tree.array true).coeff ν = 0 := by
    apply Subtype.ext
    have germ := O.coefficient_germ.trans
      (congrArg (fun e => (((C.tree.array true).coeff e) : Germ (𝓝 b) ℂ))
        (exponentOfCoordinates_coordinates m ν))
    exact germ.symm.trans (Germ.coe_eq.mpr vanishes)
  obtain ⟨sign, hsign⟩ := hit
  cases sign
  · exact hsign (sides.symm.trans coeff)
  · exact hsign coeff

#print axioms array_isZero_of_real_zero_on_target_tail

end Hilbert16.CleanRoom
