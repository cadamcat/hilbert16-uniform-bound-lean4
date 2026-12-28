import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolGrowth
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # Prepared word evaluations and their owning symbol bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16
open Blueprint OwningSymbols CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}

/-- Read an owning symbol of a selected word packet on the preceding fringe.
The composite map supplies that packet's exact evaluation and growth,
with the original geometry and lift. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:245–313,356–402,513–534`. -/
theorem Blueprint.LooseEvaluationMap.owningSymbol_germ_bound_on_preceding_fringe_at_rate
    (M : LooseEvaluationMap C Q) {slot : ComplexDerivativeSlot (n + k)} {l : Fin m}
    (s : OwningDerivativeSymbol Q l slot)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (R : PacketRequest m n k b) (tail : TailRequest l R) (guarded : TailUsesGuarded R)
    (backstep : R.backstep = W.backstep) (sideEq : R.minimumSideWeight = W.minimumSideWeight)
    (hW : (M.prepare (s.demand R tail)).Refines W) {K : ℝ}
    (growth : PacketLabelGrowth A E (M.prepare (s.demand R tail)) K)
    (sideWord : M.sideNeed (s.demand R tail) K ≤ W.minimumSideWeight)
    (sideSymbol : s.sideNeed R (M.growthTransport (s.demand R tail) K) ≤ W.minimumSideWeight)
    {η : ℝ} (hη : 0 < η)
    (sideFringe : 2 * (s.growth R (M.growthTransport (s.demand R tail) K) + 1) / η ≤ W.minimumSideWeight) :
    ∃ (H : RateThreshold m) (M₀ : ℝ), 0 ≤ M₀ ∧ CommonFar A H ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space (j.val + 1)),
        (sign, (⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
        ∀ u ∈ R.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).fringe →
        (A.test i).InWindow H z.re →
        ‖germJet (s.atlas.raw sign ⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩)
          ((E i).lift sign ⟨j.val + 1, hj⟩) ((A.test i).input z) u‖ ≤
          M₀ * Real.exp (η * (((A.test i).geometry.determination sign j).scale j z).re) := by
  let R' := s.demand R tail
  have prepares : (M.prepare R').Refines W := hW
  have inputGrowth : PacketLabelGrowth A E (M.prepare R') K := growth
  have sideMap : M.sideNeed R' K ≤ R'.minimumSideWeight := by
    rw [(s.demand_loose R tail).minimumSideWeight, sideEq]
    exact sideWord
  let U := R'.overlay W
  let weak := PacketRequest.overlay_refines_right ((M.refines R').trans prepares)
  let A' := A.weaken weak rfl
  let E' : ∀ i, PacketEvaluation Q (A'.test i) :=
    fun i => M.evaluateOverlay prepares (E i)
  have covers : R'.Refines U := PacketRequest.overlay_refines_left R'.refines_refl ((M.refines R').trans prepares)
  obtain ⟨B', _⟩ := M.boundsOfBase ι R' W prepares A E K B inputGrowth sideMap
  have grows := M.growthOfBase ι R' W prepares A E R' K (PacketRequest.GrowthExtension.refl _) inputGrowth
  have sideTail : s.sideNeed R (M.growthTransport R' K) ≤ R.minimumSideWeight := by
    rw [sideEq]
    exact sideSymbol
  have ⟨X⟩ := s.bounds R tail guarded U covers ι A' E' B' (M.growthTransport R' K) grows sideTail
  have tailGrowth := s.growthOfBase R tail U covers ι A' E' R tail (M.growthTransport R' K)
    (PacketRequest.GrowthExtension.refl _) grows
  have hside : 2 * (s.growth R (M.growthTransport R' K) + 1) / η ≤ U.minimumSideWeight := sideFringe
  obtain ⟨H, common, bound⟩ := tail_germJet_bound_on_preceding_fringe_at_rate X backstep
    (by exact Finset.subset_union_left) rates tailGrowth hη hside
  refine ⟨H, Real.exp (max (s.growth R (M.growthTransport R' K)) 0), (Real.exp_pos _).le, common, ?_⟩
  intro i sign j hj α label u word z fringe target
  have geometry : (A'.test i).geometry = (A.test i).geometry :=
    (A.test i).weaken_geometry_of_backstep weak rfl
  have lifts : (E' i).lift = (E i).lift := M.evaluateOverlay_lift prepares (E i)
  have fringe' : z ∈ ((A'.test i).geometry.room sign j).fringe := by rwa [geometry]
  have estimate := bound i sign j hj α label u word z fringe' target
  rw [lifts, geometry] at estimate
  exact estimate

/-- The unit exponent specializes the same selected map. -/
theorem Blueprint.LooseEvaluationMap.owningSymbol_germ_bound_on_preceding_fringe
    (M : LooseEvaluationMap C Q) {slot : ComplexDerivativeSlot (n + k)} {l : Fin m}
    (s : OwningDerivativeSymbol Q l slot)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (R : PacketRequest m n k b) (tail : TailRequest l R) (guarded : TailUsesGuarded R)
    (backstep : R.backstep = W.backstep) (sideEq : R.minimumSideWeight = W.minimumSideWeight)
    (hW : (M.prepare (s.demand R tail)).Refines W) {K : ℝ}
    (growth : PacketLabelGrowth A E (M.prepare (s.demand R tail)) K)
    (sideWord : M.sideNeed (s.demand R tail) K ≤ W.minimumSideWeight)
    (sideSymbol : s.sideNeed R (M.growthTransport (s.demand R tail) K) ≤ W.minimumSideWeight)
    (sideFringe : 2 * (s.growth R (M.growthTransport (s.demand R tail) K) + 1) ≤ W.minimumSideWeight) :
    ∃ (H : RateThreshold m) (M₀ : ℝ), 0 ≤ M₀ ∧ CommonFar A H ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space (j.val + 1)),
        (sign, (⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
        ∀ u ∈ R.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).fringe →
        (A.test i).InWindow H z.re →
        ‖germJet (s.atlas.raw sign ⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩)
          ((E i).lift sign ⟨j.val + 1, hj⟩) ((A.test i).input z) u‖ ≤
          M₀ * Real.exp ((((A.test i).geometry.determination sign j).scale j z).re) := by
  simpa only [one_mul] using
    M.owningSymbol_germ_bound_on_preceding_fringe_at_rate s A E B rates R tail guarded backstep sideEq
      hW growth sideWord sideSymbol one_pos (by simpa only [div_one] using sideFringe)

private theorem test_weaken_overlay (T : PacketTest F n b W) (S : PacketRequest m n k b)
    (h : (S.overlay W).Refines W) : T.weaken h = T.withItems (S.overlay W) := by
  have geometry : (T.weaken h).geometry = T.geometry :=
    restrictAngularGeometry_self _ T.geometry_backstep.symm _
  cases T
  simp only [PacketTest.withItems, PacketTest.weaken] at geometry ⊢
  congr 1

/-- At the prepared demand of a word, its evaluation keeps the original lifts and covers every
point covered by the original evaluation. Its test family uses the word demands at the original
numerical controls and ordinary rooms. Source: `04-calculus.tex:46–77,95–127,245–313`. -/
theorem Blueprint.LooseEvaluationMap.exists_evaluation_at_controls (M : LooseEvaluationMap C Q)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (S : PacketRequest m n k b) (hprepare : (M.prepare S).Refines W) :
    ∃ E' : ∀ i, PacketEvaluation Q ((A.withItems (S.overlay W)).test i),
      (∀ i, (E' i).lift = (E i).lift) ∧
      ∀ i z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
        ((A.withItems (S.overlay W)).test i).CoverAt (E' i).domain (E' i).backgroundRawDomain z := by
  classical
  have transport (i : ι) (T : PacketTest F n b (S.overlay W))
      (hT : T = (A.withItems (S.overlay W)).test i)
      (e : PacketEvaluation Q T) (hlift : e.lift = (E i).lift)
      (covers : ∀ z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
        T.CoverAt e.domain e.backgroundRawDomain z) :
      ∃ e' : PacketEvaluation Q ((A.withItems (S.overlay W)).test i),
        e'.lift = (E i).lift ∧ ∀ z, (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z →
          ((A.withItems (S.overlay W)).test i).CoverAt e'.domain e'.backgroundRawDomain z := by
    subst T
    exact ⟨e, hlift, covers⟩
  have paid (i : ι) := transport i _ (test_weaken_overlay (A.test i) S _)
    (M.evaluateOverlay hprepare (E i)) (M.evaluateOverlay_lift hprepare (E i))
    (fun z hz => M.coverage S W hprepare (A.test i) (E i) z hz)
  choose evaluation lifts coverage using paid
  exact ⟨evaluation, lifts, coverage⟩

#print axioms Blueprint.LooseEvaluationMap.owningSymbol_germ_bound_on_preceding_fringe_at_rate
#print axioms Blueprint.LooseEvaluationMap.owningSymbol_germ_bound_on_preceding_fringe
#print axioms Blueprint.LooseEvaluationMap.exists_evaluation_at_controls

end Hilbert16
