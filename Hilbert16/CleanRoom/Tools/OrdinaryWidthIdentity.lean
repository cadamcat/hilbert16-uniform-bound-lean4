import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.BoundedOrdinaryCoefficients
import Hilbert16.CleanRoom.Tools.PhysicalTaylorNormalization
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.Retest.PrefixSupport
/-! # Exact monomial width identity on the completed center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I D : Endpoint source}

/-- Equality of two pure monomials at all the selected saturated
anchors forces equality of the exponent vectors. -/
theorem Endpoint.monomial_eq_of_anchor_eq (D : Endpoint source) {γ ν : Space D.m}
    (eq : ∀ a, monomialValue D.field γ (D.anchors.point a) =
      monomialValue D.field ν (D.anchors.point a)) : γ=ν := by
  have read (a : ℕ) (μ : Space D.m) :
      monomialValue D.field μ (D.anchors.point a) = Factors.exponential μ (D.anchors.flag.scale a) := by
    unfold monomialValue Factors.exponential
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (μ j * ·) ((congrFun (RealPacketField.scale_eq_real D.field _ (D.anchors.admissible a)) j).trans
      ((D.field.core.realScale_identity _ (D.anchors.admissible a) j).trans (D.anchors.flag_scale a j).symm))
  have first : ∀ᶠ a in atTop, Factors.exponential (γ-ν) (D.anchors.flag.scale a) ≤ 1 := by
    refine Eventually.of_forall fun a => ?_
    have h := (eq a).le
    rw [read,read] at h
    have e := (Factors.exponential_power_iff γ ν (D.anchors.flag.scale a) 1).mp
      (by simpa only [pow_one] using h)
    change Factors.exponential (fun j => γ j - ν j) (D.anchors.flag.scale a) ≤ 1
    simpa only [Nat.cast_one,one_mul] using e
  have second : ∀ᶠ a in atTop, Factors.exponential (-(γ-ν)) (D.anchors.flag.scale a) ≤ 1 := by
    refine Eventually.of_forall fun a => ?_
    have h := (eq a).symm.le
    rw [read,read] at h
    have e := (Factors.exponential_power_iff ν γ (D.anchors.flag.scale a) 1).mp
      (by simpa only [pow_one] using h)
    change Factors.exponential (fun j => -(γ j - ν j)) (D.anchors.flag.scale a) ≤ 1
    simpa only [Nat.cast_one,one_mul,neg_sub] using e
  have le := (Factors.exponential_le_one_iff D.anchors.flag _).mp first
  have ge := (Factors.exponential_le_one_iff D.anchors.flag _).mp second
  rw [negate_order,neg_nonneg] at ge
  exact sub_eq_zero.mp ((exponentOfCoordinates_eq_zero_iff _).mp (le_antisymm ge le))

namespace InductionCases

/-- The selected numerical center root is the value of the
ordinary monomial root at the actual center anchor. -/
theorem ordinaryCenterScale_at_anchor (D : Endpoint source) (i : Fin (D.d+1))
    (nz : ¬ (D.slots i).core.tree.array.IsZero) (l : ℕ) (hl : 0 < l) (a : ℕ) :
    ordinaryCenterScale D i nz l (D.anchors.point a) = centerScale D i nz l a := by
  unfold ordinaryCenterScale centerScale Endpoint.leadingSize
  change _ = (Real.exp (-(∑ j, exponentCoordinates D.m (D.firstExponent i nz) j *
    D.field.scale (D.anchors.point a) j))) ^ (1 / (2 * (l:ℝ)))
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Nat.cast_mul,Nat.cast_two]
  congr 1
  ring

/-- When the actual pure width agrees with the prescribed leading
root at selected anchors, it agrees on the whole real domain of
the completed center. -/
theorem root_width_identity (h : I.Earlier D) (w : StageWidth I) (pure : w.unit = .const 1)
    (i : Fin (D.d+1)) (nz : ¬ (D.slots i).core.tree.array.IsZero) (l : ℕ) (hl : 0 < l)
    (sample : ∀ a, w.current I (I.inputAt D h (D.anchors.point a)) = centerScale D i nz l a) :
    ∀ x ∈ D.field.core.realDomain,
      w.current I (I.inputAt D h x) = ordinaryCenterScale D i nz l x := by
  obtain ⟨same,_⟩ := h.current
  let γ := w.exponent ∘ Fin.cast same
  let ν : Space D.m := fun j => exponentCoordinates D.m (D.firstExponent i nz) j / ((2*l:ℕ):ℝ)
  have read (x) (hx : x ∈ D.field.core.realDomain) :
      w.current I (I.inputAt D h x) = monomialValue D.field γ x := by
    rw [Width.current_of_pure pure]
    exact (h.monomial_back same _ _ hx).symm
  have root (x : Space (D.n+D.k)) : ordinaryCenterScale D i nz l x = monomialValue D.field ν x := by
    unfold ordinaryCenterScale monomialValue
    congr 1
    rw [neg_div,Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [ν]
    ring
  have eq : γ=ν := D.monomial_eq_of_anchor_eq (fun a => by
    rw [← read _ (D.anchors.admissible a),← root,ordinaryCenterScale_at_anchor D i nz l hl]
    exact sample a)
  intro x hx
  rw [read x hx,eq,root]

#print axioms Endpoint.monomial_eq_of_anchor_eq
#print axioms ordinaryCenterScale_at_anchor
#print axioms root_width_identity

end InductionCases
end Hilbert16.CleanRoom
