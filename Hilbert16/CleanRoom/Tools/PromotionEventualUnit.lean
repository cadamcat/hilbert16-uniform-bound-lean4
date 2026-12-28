import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ChosenNormalization
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionChosenUnit
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionSignedOriginal
import Hilbert16.CleanRoom.Tools.PromotionSuffixMonomial
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.CleanRoom.ZeroExit
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed unit before the final common product restriction

The physical input map and reference clock at the corrected hits
need only be exact eventually to identify the limiting unit. The
positive formal quotient is retained from the calculation before
correction and the final common product restriction retains its
first paired coefficient.
Source: `05-elimination.tex:383–401,627–635,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Z : Endpoint source}

/-- The nonzero signed Taylor limit determines the actual first
exponent on the corrected chart from eventual exact scalar and
monomial reads at its anchors. -/
theorem unit_of_axis_factorization (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (X.d+1)) (p : ℕ) (j : Fin (E.d+1)) (γ ν : Space E.m)
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (idx : ℕ → ℕ) (w : ℕ → ℝ)
    {c : ℝ} (hc : c ≠ 0)
    (lim : Tendsto (fun a => (X.samples i (idx a) / X.leadingSize i nz (idx a)) / w a^p) atTop (𝓝 c))
    (scalar : ∀ᶠ a in atTop, E.samples j a = X.samples i (idx a))
    (factor : ∀ᶠ a in atTop, monomialValue E.field γ (E.anchors.point a) =
      X.leadingSize i nz (idx a) * monomialValue E.field ν (E.anchors.point a)^p)
    {d : ℝ} (hd : d ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / w a) atTop (𝓝 d))
    (ok : (E.history.packet (.mul (.base j) (.monomial (-γ)))).isSome)
    (positive : ((E.history.packet (.mul (.base j) (.monomial (-γ)))).get ok).Positive) : E.UnitAt j := by
  let f : E.Expression := .mul (.base j) (.monomial (-γ))
  have ne : ¬ (E.slots j).core.tree.array.IsZero := by
    intro zero
    obtain ⟨a,hzero,hscalar,hlimit⟩ := ((E.samples_zero j zero).and (scalar.and (lim.eventually_ne hc))).exists
    rw [hscalar] at hzero
    apply hlimit
    change (X.samples i (idx a) / X.leadingSize i nz (idx a)) / w a^p = 0
    rw [hzero,zero_div,zero_div]
  have read : Tendsto (E.history.value f ∘ E.anchors.point) atTop (𝓝 (c/d^p)) := by
    refine (lim.div (calibrated.pow p) (pow_ne_zero _ hd)).congr' ?_
    filter_upwards [calibrated.eventually_ne hd,scalar,factor] with a ha hs hf
    have nw : w a ≠ 0 := fun h => ha (by rw [h,div_zero])
    have nw' : monomialValue E.field ν (E.anchors.point a) ≠ 0 := Real.exp_ne_zero _
    have na : X.leadingSize i nz (idx a) ≠ 0 := Real.exp_ne_zero _
    have value : E.history.value f (E.anchors.point a) = E.samples j a / monomialValue E.field γ (E.anchors.point a) := by
      simp only [f,StageHistory.value,PacketFormula.value,PacketFormula.eval,Endpoint.samples,
        monomialValue,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg,Real.exp_neg,div_eq_mul_inv]
      simp only [Function.comp_apply,Endpoint.field,inv_inv]
    change (X.samples i (idx a) / X.leadingSize i nz (idx a) / w a^p) /
      (monomialValue E.field ν (E.anchors.point a) / w a)^p = E.history.value f (E.anchors.point a)
    rw [value,hf,hs,div_pow]
    field_simp [nw,nw',na]
    <;> ring
  exact (E.unit_of_positive_chosen_normalization calculus _ ne γ f rfl ok positive
    (div_ne_zero hc (pow_ne_zero _ hd)) read).2

/-- The retained leading exponent and promoted monomial are the same
computed formula before and after the final anchor correction. -/
theorem positive_axis_exponent_after_correction (i : Fin (X.d+1)) (p : ℕ)
    (V : Segment X I E) (W : Segment X I Z)
    (same : E.SameCalculatedFields Z) (retain : V.retention = W.retention)
    (j : Fin (E.d+1)) (j' : Fin (Z.d+1)) (slot : j.val = j'.val)
    (ν : Space E.m) (ν' : Space Z.m) (exponent : HEq ν ν')
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (ok : (E.history.packet (.mul (.base j) (.monomial (-(V.axisExponent i p nz ν))))).isSome)
    (positive : ((E.history.packet (.mul (.base j) (.monomial (-(V.axisExponent i p nz ν))))).get ok).Positive) :
    ∃ ok' : (Z.history.packet (.mul (.base j') (.monomial (-(W.axisExponent i p nz ν'))))).isSome,
      ((Z.history.packet (.mul (.base j') (.monomial (-(W.axisExponent i p nz ν'))))).get ok').Positive := by
  obtain ⟨B,H,rfl⟩ := same
  obtain rfl : j = j' := Fin.ext slot
  obtain rfl := eq_of_heq exponent
  have node : V.oldNode = W.oldNode := by
    funext j
    change Fin.cast V.sameFlag (V.retention.node j) = Fin.cast W.sameFlag (W.retention.node j)
    rw [retain]
    rfl
  have exp : V.axisExponent i p nz ν = W.axisExponent i p nz ν := by
    simp only [Segment.axisExponent,Segment.oldNodeEmbedding,node]
    rfl
  exact (show E.SameCalculatedFields H.endpoint from ⟨B,H,rfl⟩).positive _ _ (by rw [exp]; rfl) ok positive

#print axioms unit_of_axis_factorization
#print axioms positive_axis_exponent_after_correction

namespace PromotionCall

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin) {I E Z : Endpoint origin.prepared}

theorem unit_of_eventual_factorization (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j))
    (j : Fin (E.d+1)) (γ ν : Space E.m)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (scalar : ∀ᶠ a in atTop, E.samples j a = Q.X.samples Q.i (Q.clock (s a)))
    (factor : ∀ᶠ a in atTop, monomialValue E.field γ (E.anchors.point a) =
      Q.X.leadingSize Q.i nz (Q.clock (s a)) * monomialValue E.field ν (E.anchors.point a)^Q.r)
    {d : ℝ} (hd : d ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue E.field ν (E.anchors.point a) / Q.w (s a)) atTop (𝓝 d))
    (ok : (E.history.packet (.mul (.base j) (.monomial (-γ)))).isSome)
    (positive : ((E.history.packet (.mul (.base j) (.monomial (-γ)))).get ok).Positive) : E.UnitAt j := by
  obtain ⟨nz₀,c,hc,lim⟩ := Q.original_signed_limit negligible
  have same : nz₀ = nz := Subsingleton.elim _ _
  subst nz₀
  exact unit_of_axis_factorization Q.available.1 Q.i Q.r j γ ν nz (Q.clock ∘ s) (Q.w ∘ s)
    hc (lim.comp hs.tendsto_atTop) scalar factor hd calibrated ok positive

theorem positive_prescribed_after_correction (V : Segment Q.X I E) (W : Segment Q.X I Z)
    (same : E.SameCalculatedFields Z) (retain : V.retention = W.retention)
    (j : Fin (E.d+1)) (j' : Fin (Z.d+1)) (slot : j.val = j'.val)
    (ν : Space E.m) (ν' : Space Z.m) (exponent : HEq ν ν')
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero)
    (ok : (E.history.packet (.mul (.base j) (.monomial (-(Q.prescribedExponent V nz ν))))).isSome)
    (positive : ((E.history.packet (.mul (.base j) (.monomial (-(Q.prescribedExponent V nz ν))))).get ok).Positive) :
    ∃ ok' : (Z.history.packet (.mul (.base j') (.monomial (-(Q.prescribedExponent W nz ν'))))).isSome,
      ((Z.history.packet (.mul (.base j') (.monomial (-(Q.prescribedExponent W nz ν'))))).get ok').Positive := by
  exact positive_axis_exponent_after_correction Q.i Q.r V W same retain j j' slot ν ν' exponent nz ok positive

#print axioms unit_of_eventual_factorization
#print axioms positive_prescribed_after_correction

end PromotionCall
end Hilbert16.CleanRoom.InductionCases
