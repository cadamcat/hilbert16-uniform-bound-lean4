import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionChosenUnit
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryNormalization
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.TransverseUnit
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.FlagSequences.ExponentTransport
/-! # The prescribed normalization throughout ordinary variations

The retained leading exponent and the promoted width exponent
factor the prescribed monomial on the entire real chart. Its
width unit has one common positive limit on all fixed-free
continuations. Source: `05-elimination.tex:120–135,439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I I₀ E Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

/-- The original first exponent and the prescribed transverse monomial
at the directional order, expressed in the completed scale table. -/
def Segment.axisExponent (V : Segment X I₀ E) (i : Fin (X.d+1)) (p : ℕ)
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (ν : Space E.m) : Space E.m :=
  extendScaleCoefficient V.oldNodeEmbedding (exponentCoordinates X.m (X.firstExponent i nz)) + p • ν

namespace InductionCases

/-- The factorization of the monomial is valid at every admitted
input, before performing the final anchor correction. -/
theorem axis_exponent_monomial_at (V : Segment X I₀ E) (i : Fin (X.d+1)) (p : ℕ)
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (ν : Space E.m)
    (x : Space (E.n+E.k))
    (current : ∀ i, E.field.scale x (V.oldNode i) = X.field.scale (V.input x) i) :
    monomialValue E.field (V.axisExponent i p nz ν) x =
      monomialValue X.field (exponentCoordinates X.m (X.firstExponent i nz)) (V.input x) *
        monomialValue E.field ν x^p := by
  let γ := exponentCoordinates X.m (X.firstExponent i nz)
  let old := OrderEmbedding.ofStrictMono V.oldNode (fun i j h => by
    change (V.retention.node i).val < (V.retention.node j).val
    exact V.retention.node.strictMono h)
  have sum : (∑ j, (extendScaleCoefficient old γ + p • ν) j * E.field.scale x j) =
      (∑ j, γ j * X.field.scale (V.input x) j) +
      (p : ℝ) * (∑ j, ν j * E.field.scale x j) := by
    have term (j : Fin E.m) : (extendScaleCoefficient old γ + p • ν) j * E.field.scale x j =
        extendScaleCoefficient old γ j * E.field.scale x j + (p : ℝ) * (ν j * E.field.scale x j) := by
      change (extendScaleCoefficient old γ j + p • ν j) * E.field.scale x j = _
      rw [nsmul_eq_mul]
      ring
    simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,extendScaleCoefficient_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show old j = V.oldNode j from rfl,current j]
  simp only [monomialValue]
  change Real.exp (-(∑ j, (extendScaleCoefficient old γ + p • ν) j * E.field.scale x j)) = _
  rw [sum,neg_add,Real.exp_add,show -((p : ℝ) * (∑ j, ν j * E.field.scale x j)) =
    (p : ℝ) * (-(∑ j, ν j * E.field.scale x j)) by ring,Real.exp_nat_mul]

set_option maxHeartbeats 2600000 in
/-- The Taylor bound after factoring the original leading monomial
implies a common bound for the prescribed normalization. The
constant in the regular width unit is independent of the chosen
ordinary continuation. -/
theorem axis_normalization_of_suffix_taylor
    (calculus : Packages.FormulaPacketClosure source)
    (R : LiftRequest U I L) (V : Segment X I₀ E) (i : Fin (X.d+1)) (p : ℕ)
    (current : ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop, ∀ i,
        let x := E.inputAt Z tail (Z.anchors.point a)
        E.field.scale x (V.oldNode i) = X.field.scale (V.input x) i)
    (j : Fin (E.d+1)) (h : I.Earlier E) (sameFlag : I.m = E.m)
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    {d l : ℕ} {b : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b q ξ) (K : ℝ) (hK : 0 < K)
    (taylor : ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop,
        let x := E.inputAt Z tail (Z.anchors.point a)
        |(E.slots j).value x| ≤
          K * monomialValue X.field (exponentCoordinates X.m (X.firstExponent i nz)) (V.input x) *
            (R.currentPower (h.trans tail) a)^p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Z : Endpoint source) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop,
        let x := E.inputAt Z tail (Z.anchors.point a)
        |(E.slots j).value x| ≤
          M * monomialValue E.field (V.axisExponent i p nz (R.width.exponent ∘ Fin.cast sameFlag.symm)) x := by
  obtain ⟨ok,result,_⟩ := (calculus.1 I).1 R.width.unit R.regular.1
  obtain ⟨c,hc,lim⟩ := R.regular.2.2
  refine ⟨K*(c+1)^p,by positivity,?_⟩
  intro Z tail fixed
  let later := h.trans tail
  let x := fun a => E.inputAt Z tail (Z.anchors.point a)
  let y := fun a => I.inputAt Z later (Z.anchors.point a)
  let unit := I.history.value R.width.unit ∘ y
  let ν := R.width.exponent ∘ Fin.cast sameFlag.symm
  have hy : ∀ᶠ a in atTop, y a ∈ I.field.core.realDomain :=
    Eventually.of_forall fun a => later.inside _ (Z.anchors.admissible a)
  have unitLim : Tendsto unit atTop (𝓝 c) := I.history.tendsto_value_tracking R.width.unit ok
    (result.2.2.2 R.regular.2.1) result.1 later.tracks_anchors hy (lim.comp later.tracks_anchors.1)
  have mono (a : ℕ) : monomialValue I.field R.width.exponent (y a) = monomialValue E.field ν (x a) := by
    have read := h.read_monomial sameFlag.symm ν (x a) (tail.inside _ (Z.anchors.admissible a))
    have exp : ν ∘ Fin.cast sameFlag = R.width.exponent := by
      funext j
      simp [ν,Function.comp_def]
    rw [exp] at read
    change monomialValue I.field R.width.exponent (I.inputAt E h (x a)) = _ at read
    rw [show y a = I.inputAt E h (x a) from congrFun (Endpoint.inputAt_trans h tail) (Z.anchors.point a)]
    exact read
  have width (a : ℕ) : R.currentPower later a = unit a * monomialValue E.field ν (x a) := by
    change R.width.current I (y a) ^ R.mode.power = _
    rw [mode,Transverse.power,pow_one]
    refine (Width.current_product I R.width (y a)).trans ?_
    rw [RealPacketField.monomial,exponentCoordinates_ofCoordinates]
    change unit a * monomialValue I.field R.width.exponent (y a) = _
    rw [mono]
  have absUnit := unitLim.abs.eventually (gt_mem_nhds (by rw [abs_of_pos hc]; exact lt_add_one c))
  filter_upwards [taylor Z tail fixed,absUnit,current Z tail fixed] with a ha hu hc
  change |(E.slots j).value (x a)| ≤
    (K*(c+1)^p) * monomialValue E.field (V.axisExponent i p nz ν) (x a)
  rw [axis_exponent_monomial_at V i p nz ν (x a) hc]
  let original := monomialValue X.field (exponentCoordinates X.m (X.firstExponent i nz)) (V.input (x a))
  let promoted := monomialValue E.field ν (x a)
  have hp : 0 < promoted := Real.exp_pos _
  have hn : 0 < original := Real.exp_pos _
  change |(E.slots j).value (x a)| ≤ K * original * (R.currentPower later a)^p at ha
  rw [width,mul_pow] at ha
  have power : (unit a)^p ≤ (c+1)^p := by
    calc
      (unit a)^p ≤ |(unit a)^p| := le_abs_self _
      _ = |unit a|^p := abs_pow _ _
      _ ≤ (c+1)^p := pow_le_pow_left₀ (abs_nonneg _) hu.le _
  calc
    _ ≤ K*original*((unit a)^p*promoted^p) := ha
    _ ≤ K*original*((c+1)^p*promoted^p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right power (pow_nonneg hp.le _)) (mul_nonneg hK.le hn.le)
    _ = _ := by ring

#print axioms axis_exponent_monomial_at
#print axioms axis_normalization_of_suffix_taylor

namespace PromotionCall

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin) {U I I₀ E Y J D : Endpoint origin.prepared}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest U I L) (V : Segment Q.X I₀ E)

theorem prescribedExponent_monomial_at
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (ν : Space E.m)
    (x : Space (E.n+E.k))
    (current : ∀ i, E.field.scale x (V.oldNode i) = Q.X.field.scale (V.input x) i) :
    monomialValue E.field (Q.prescribedExponent V nz ν) x =
      monomialValue Q.X.field (exponentCoordinates Q.X.m (Q.X.firstExponent Q.i nz)) (V.input x) *
        monomialValue E.field ν x^Q.r := by
  exact axis_exponent_monomial_at V Q.i Q.r nz ν x current

theorem promoted_normalization_of_suffix_taylor
    (current : ∀ (Z : Endpoint origin.prepared) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop, ∀ i,
        let x := E.inputAt Z tail (Z.anchors.point a)
        E.field.scale x (V.oldNode i) = Q.X.field.scale (V.input x) i)
    (j : Fin (E.d+1)) (h : I.Earlier E) (sameFlag : I.m = E.m)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero)
    {d l : ℕ} {b : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b q ξ) (K : ℝ) (hK : 0 < K)
    (taylor : ∀ (Z : Endpoint origin.prepared) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop,
        let x := E.inputAt Z tail (Z.anchors.point a)
        |(E.slots j).value x| ≤
          K * monomialValue Q.X.field (exponentCoordinates Q.X.m (Q.X.firstExponent Q.i nz)) (V.input x) *
            (R.currentPower (h.trans tail) a)^Q.r) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Z : Endpoint origin.prepared) (tail : E.Earlier Z), tail.fixedFree →
      ∀ᶠ a in atTop,
        let x := E.inputAt Z tail (Z.anchors.point a)
        |(E.slots j).value x| ≤
          M * monomialValue E.field (Q.prescribedExponent V nz (R.width.exponent ∘ Fin.cast sameFlag.symm)) x := by
  exact axis_normalization_of_suffix_taylor Q.available.1 R V Q.i Q.r current j h sameFlag nz mode K hK taylor

end PromotionCall
end InductionCases
end Hilbert16.CleanRoom
