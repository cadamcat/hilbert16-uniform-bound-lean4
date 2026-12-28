import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The normalization at a unit exit is moderate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem strict_monomial_decay (P : RealPacketField T F n b) (A : PacketRegimeWitness P.core)
    {ν : Retest.FlagExponent m} (hn : 0 < ν) :
    Tendsto (P.monomial ν ∘ A.point) atTop (𝓝 0) := by
  refine (Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero A.flag ν hn).congr ?_
  intro a
  have eq : P.scale (A.point a) = A.flag.scale a := by
    funext j
    rw [RealPacketField.scale, dite_eq_left (A.admissible a)]
    exact (A.flag_scale a j).symm
  rw [Function.comp_apply, RealPacketField.monomial, eq]

namespace Endpoint

variable (X : Endpoint source) (i : Fin (X.d + 1))

/-- The factor used to pass from the scalar to a unit is itself
two-sided moderate in the original scalar size. For a strict monomial
one additional power absorbs the unit's bound. Source:
`05-elimination.tex:69–82,627–635,687–705`. -/
theorem unit_moderate (h : X.UnitAt i) (nonzero : ¬ (X.slots i).core.tree.array.IsZero) :
    Factors.moderate (exponentCoordinates X.m (X.firstExponent i nonzero))
      (fun a => X.field.scale (X.anchors.point a)) (fun a => min 1 |X.samples i a|) := by
  obtain ⟨nz,ok,_,limit⟩ := h
  let R := (X.history.packet (X.division i nz)).get ok
  let ν := X.firstExponent i nz
  let size := fun a => min 1 |X.samples i a|
  let g := X.field.monomial ν ∘ X.anchors.point
  have nonneg (a) : 0 ≤ size a := le_min zero_le_one (abs_nonneg _)
  have bounded (a) : size a ^ 2 ≤ 1 :=
    pow_le_one₀ (nonneg a) (min_le_left _ _)
  have positive (a) : 0 < g a := Real.exp_pos _
  have actual := (X.normalized i nz (Option.some_get ok).symm).2.2
  have tail := PacketFormula.result_tail X.slots X.anchors
    (X.history.packet_result _ (Option.some_get ok).symm)
  obtain ⟨c, hlim⟩ : ∃ c : ℂ, Tendsto (fun a => (R.value (X.anchors.point a) : ℂ))
      atTop (𝓝 c) := ⟨_,(limit true).2⟩
  have hn : 0 ≤ ν := X.first_nonnegative i nz
  have lower : ∀ᶠ a in atTop, size a ^ 2 ≤ g a := by
    rcases hn.eq_or_lt with he | hp
    · have eq : exponentCoordinates X.m ν = 0 := by
        rw [← he, ← exponentOfCoordinates_zero X.m, exponentCoordinates_ofCoordinates]
      exact Eventually.of_forall fun a => by
        simpa [g, RealPacketField.monomial, eq] using bounded a
    · have limg : Tendsto g atTop (𝓝 0) := strict_monomial_decay X.field X.anchors hp
      have prod : Tendsto (fun a => g a * ‖(R.value (X.anchors.point a) : ℂ)‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using limg.mul (hlim.norm.pow 2)
      filter_upwards [tail, prod.eventually (gt_mem_nhds zero_lt_one)] with a ha small
      have eq : X.samples i a = g a * R.value (X.anchors.point a) := actual _ ha
      rw [Complex.norm_real, Real.norm_eq_abs] at small
      calc
        size a ^ 2 ≤ |X.samples i a| ^ 2 := pow_le_pow_left₀ (nonneg a) (min_le_right _ _) _
        _ = g a * (g a * |R.value (X.anchors.point a)| ^ 2) := by
          rw [eq, abs_mul, abs_of_pos (positive a)]
          ring
        _ ≤ g a := mul_le_of_le_one_right (positive a).le small.le
  refine ⟨2, ?_⟩
  filter_upwards [lower, monomial_eventually_le X.field X.anchors hn] with a ha hs
  have le : g a ≤ 1 := (le_abs_self _).trans hs
  exact ⟨ha, (bounded a).trans ((one_le_inv₀ (positive a)).mpr le)⟩

#print axioms unit_moderate

end Endpoint
end Hilbert16.CleanRoom
