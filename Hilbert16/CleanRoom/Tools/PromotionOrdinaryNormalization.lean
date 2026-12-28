import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionChosenUnit
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionSuffixNormalization
import Hilbert16.CleanRoom.Tools.PromotionUniformTaylor
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # Positivity of the promoted normalization before correction

Uniform Taylor bounds on the actual independent ordinary variations
imply positivity of the quotient by the prescribed monomial. The
field list of the completed lift is kept by the subsequent
correction, and the final exact numerical limit supplies its unit.
Source: `05-elimination.tex:439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

variable (E : Endpoint source)

/-- A common numerical bound on every actual ordinary continuation
is a bound on a fixed ordinary neighborhood. -/
theorem boundedNear_of_suffix_bound (f : Space (E.n+E.k) → ℝ) (M : ℝ) (hM : 0 < M)
    (bound : ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop, |f (E.inputAt Z tail (Z.anchors.point a))| ≤ M) :
    PacketFormula.BoundedNear E.anchors.point E.b f := by
  obtain ⟨r,hr,ev⟩ := E.ordinary_of_suffix (fun y => |f y| ≤ M) bound
  refine ⟨r,M,hr,hM,?_⟩
  filter_upwards [ev] with a ha t ht
  apply ha
  · have eq : E.field.ordinaryInput (Fin.append t (E.field.freeInput (E.anchors.point a))) = t :=
      funext fun _ => Fin.append_left _ _ _
    exact eq.symm ▸ mem_ball.mp ht
  · exact funext fun _ => Fin.append_right _ _ _

/-- The uniform pointwise width-power bound on every ordinary
variation justifies the formal positivity test for this quotient. -/
theorem positive_normalization_of_suffix_bound (calculus : Packages.FormulaPacketClosure source)
    (i : Fin (E.d+1)) (γ : Space E.m) (M : ℝ) (hM : 0 < M)
    (bound : ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop, |(E.slots i).value (E.inputAt Z tail (Z.anchors.point a))| ≤
        M * monomialValue E.field γ (E.inputAt Z tail (Z.anchors.point a))) :
    ∃ ok : (E.history.packet (.mul (.base i) (.monomial (-γ)))).isSome,
      ((E.history.packet (.mul (.base i) (.monomial (-γ)))).get ok).Positive := by
  let f : E.Expression := .mul (.base i) (.monomial (-γ))
  have adm : Stage.wellFormed E.slots E.anchors f := ⟨trivial,trivial⟩
  obtain ⟨ok,result,_⟩ := (calculus.1 E).1 f adm
  refine ⟨ok,result.2.2.2 (E.boundedNear_of_suffix_bound _ M hM ?_)⟩
  intro Z tail fixed
  filter_upwards [bound Z tail fixed] with a ha
  let x := E.inputAt Z tail (Z.anchors.point a)
  have value : E.history.value f x = (E.slots i).value x / monomialValue E.field γ x := by
    simp only [f,StageHistory.value,PacketFormula.value,PacketFormula.eval,monomialValue,
      Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg,Real.exp_neg,div_eq_mul_inv]
    simp only [Function.comp_apply,Endpoint.field,inv_inv]
  change |E.history.value f x| ≤ M
  have pos : 0 < monomialValue E.field γ x := Real.exp_pos _
  rw [value,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  exact ha

end Endpoint

namespace InductionCases.PromotionCall

variable {origin : RootCertificate P A} (Q : PromotionCall origin)
  {I E Z : Endpoint origin.prepared} {V : Segment Q.X I E} {W : Segment Q.X I Z}

/-- On the corrected field list the nonzero calibrated limit and
the uniform bound tested before correction give the actual unit. -/
theorem unit_from_before_correction (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j))
    (same : E.SameCalculatedFields Z)
    (hits : W.Hits) (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero)
    (ν : Space Z.m) (j : Fin (E.d+1)) (γ : Space E.m)
    (formula : HEq (PacketFormula.mul (.base j) (.monomial (-γ)) : E.Expression)
      (PacketFormula.mul (.base (W.outputSlot Q.i hits.slots)) (.monomial (-(Q.prescribedExponent W nz ν))) : Z.Expression))
    (M : ℝ) (hM : 0 < M)
    (bound : ∀ (U : Endpoint origin.prepared) (tail : E.Earlier U), tail.fixedFree →
      ∀ᶠ a in atTop, |(E.slots j).value (E.inputAt U tail (U.anchors.point a))| ≤
        M * monomialValue E.field γ (E.inputAt U tail (U.anchors.point a)))
    (s : ℕ → ℕ) (hs : StrictMono s) (clock : ∀ a, W.index a = Q.clock (s a))
    {d : ℝ} (hd : d ≠ 0)
    (calibrated : Tendsto (fun a => monomialValue Z.field ν (Z.anchors.point a) / Q.w (s a)) atTop (𝓝 d)) :
    Z.UnitAt (W.outputSlot Q.i hits.slots) := by
  obtain ⟨ok,pos⟩ := E.positive_normalization_of_suffix_bound Q.available.1 j γ M hM bound
  obtain ⟨ok',pos'⟩ := same.positive _ _ formula ok pos
  exact Q.unit_of_positive_promoted_physical_limit W negligible hits nz ν s hs clock hd calibrated ok' pos'

end InductionCases.PromotionCall

#print axioms Endpoint.boundedNear_of_suffix_bound
#print axioms Endpoint.positive_normalization_of_suffix_bound
#print axioms InductionCases.PromotionCall.unit_from_before_correction

end Hilbert16.CleanRoom
