import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GapJets
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomGaps
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Solved room reads on a selected family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The solved vertical jets on one selected room family, from its reading cut. -/
def WindowJetRead {Q : PacketRequest m n k b} {ι : Type} (σ : G.SheetRoom)
    (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (V : Set (Space n))
    (A : ControlledPacketTests F b Q ι) (lead : ℝ) : Prop :=
  (∃ D : ℝ, 0 ≤ D ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → ∀ e, 0 < e → e ≤ K → ∀ l,
    ‖realJet e (fun w : ℝ => (A.test i).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
      realJet e (realTaylor (higherOrder keep K) (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) z.re)
        z.im‖ ≤ D * |z.im| ^ (higherPower keep K + 1)) →
  ∃ (far : RateThreshold m) (bound Kg : ℝ), CommonFar A far ∧ 0 < Kg ∧
    ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor - Q.backstep + lead ≤ z.re →
      BranchColumn W.chart G.room G.wide V (A.test i) z.re →
      packetRealSourcePath (A.test i) z.re ∈ σ.realDomain →
      z ∈ (solvedDetermination G (A.test i) sign j).domain ∧
        (j.val = 0 → ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G (A.test i) sign j).domain ∧
          (∀ s₁ s₂ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand =
            G.old (A.test i).path.freeLog s₂ S.context.firstBand) ∧
          ∀ l, (A.test i).input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
              (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
            liftedTagValue (solvedLogarithms G sign j l)
                (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j)
                ((A.test i).input ((z.re : ℝ) : ℂ)) =
              (solvedDetermination G (A.test i) sign j).logarithm l ((z.re : ℝ) : ℂ)) ∧
        (∀ l, ∀ p ≤ min K Qold.taylorOrder,
          ‖realJet p (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background
              ((z.re : ℂ) + Complex.I * w) l) z.im -
            realJet p (realTaylor Qold.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ))
              z.re) z.im‖ ≤ bound * |z.im| ^ (Qold.taylorOrder + 1 - p)) ∧
        (∀ l, (A.test i).input z ∈ liftedTagDomain (solvedLogarithms G sign j l)
            (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
          liftedTagValue (solvedLogarithms G sign j l)
              (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z) =
            (solvedDetermination G (A.test i) sign j).logarithm l z) ∧
        (j.val = 0 → ∀ s₁ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand = G.tag) ∧
        ∀ r : RepresentativeAt (solvedLogarithms G sign j j)
            (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
          GrowthAt F ((solvedLogarithms G sign j j).value r.representative) ((A.test i).input z) j Kg
            ((A.test i).path.referenceLog j z.re)

/-- The gap estimate on one selected room family, from the lead past its cut.
Source: `04-calculus.tex:46–77,795–869,927–1004`. -/
def WindowGapRead {R : PacketRequest m n k b} {ι : Type} (σ : G.SheetRoom)
    (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (V : Set (Space n))
    (A : ControlledPacketTests F b R ι) (lead : ℝ) : Prop :=
  (∃ D : ℝ, 0 ≤ D ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → ∀ e, 0 < e → e ≤ K → ∀ l,
    ‖realJet e (fun w : ℝ => (A.test i).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
      realJet e (realTaylor (higherOrder keep K) (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) z.re)
        z.im‖ ≤ D * |z.im| ^ (higherPower keep K + 1)) →
  ∀ {N : ℕ} {M : ℝ}, Qold.taylorOrder ≤ N → 2 ≤ Qold.taylorOrder → 0 ≤ M →
  ∀ D₀ : ∀ i, BandDetermination (A.test i).path,
  (∀ i z l, (D₀ i).background z l =
    realTaylor N (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re z.im) →
  ∃ (far : RateThreshold m) (Cg Kg : ℝ), CommonFar A far ∧ 0 ≤ Cg ∧ 0 < Kg ∧
    ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
      BranchColumn W.chart G.room G.wide V (A.test i) z.re →
      packetRealSourcePath (A.test i) z.re ∈ σ.realDomain →
      (∀ e, Qold.taylorOrder < e → e ≤ N → ∀ l,
        ‖realJet e (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re‖ ≤ M) →
      z ∈ (solvedDetermination G (A.test i) sign j).domain ∧
        (j.val = 0 → ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G (A.test i) sign j).domain ∧
          (∀ s₁ s₂ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand =
            G.old (A.test i).path.freeLog s₂ S.context.firstBand) ∧
          ∀ l, (A.test i).input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
              (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
            liftedTagValue (solvedLogarithms G sign j l)
                (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j)
                ((A.test i).input ((z.re : ℝ) : ℂ)) =
              (solvedDetermination G (A.test i) sign j).logarithm l ((z.re : ℝ) : ℂ)) ∧ |z.im| ≤ 1 ∧
        (∀ l, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap (solvedDetermination G (A.test i) sign j) (D₀ i) z.re l)
          z.im‖ ≤ Cg * |z.im| ^ (Qold.taylorOrder - 1)) ∧
        (∀ l, (A.test i).input z ∈ liftedTagDomain (solvedLogarithms G sign j l)
            (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
          liftedTagValue (solvedLogarithms G sign j l)
              (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z) =
            (solvedDetermination G (A.test i) sign j).logarithm l z) ∧
        (∀ l, ∀ p ≤ min K Qold.taylorOrder,
          ‖realJet p (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background
              ((z.re : ℂ) + Complex.I * w) l) z.im -
            realJet p (realTaylor Qold.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ))
              z.re) z.im‖ ≤ Cg * |z.im| ^ (Qold.taylorOrder + 1 - p)) ∧
        (j.val = 0 → ∀ s₁ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand = G.tag) ∧
        ∀ r : RepresentativeAt (solvedLogarithms G sign j j)
            (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
          GrowthAt F ((solvedLogarithms G sign j j).value r.representative) ((A.test i).input z) j Kg
            ((A.test i).path.referenceLog j z.re)

/-- The gap estimate reads the vertical jets of the same selected family.
Source: `04-calculus.tex:46–77,795–869,927–1004`. -/
theorem WindowJetRead.gaps {Q : PacketRequest m n k b} {ι : Type}
    {σ : G.SheetRoom} {Qold : PacketRequest m (n + q) k (Fin.append b u)} {keep K : ℕ}
    (two : 2 ≤ K) {V : Set (Space n)} {A : ControlledPacketTests F b Q ι} {lead : ℝ}
    (solved : G.WindowJetRead σ Qold keep K V A lead) : G.WindowGapRead σ Qold keep K V A lead := by
  intro ordinaryJets N M TN twoT M0 D₀ hD₀
  obtain ⟨far₁, bound, Kg, common₁, Kg0, jetsAt⟩ := solved ordinaryJets
  let c₀ := A.commonBound
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds one_pos))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U
  set T := Qold.taylorOrder with hT
  let bound' : ℝ := max bound 0
  have bound'0 : 0 ≤ bound' := le_max_right _ _
  refine ⟨⟨far₁.comparisons ++ farU.comparisons⟩, bound' + ((N - T : ℕ) : ℝ) * M, Kg, common₁.append commonU,
    add_nonneg bound'0 (mul_nonneg (Nat.cast_nonneg _) M0), Kg0,
    fun i sign j z usable upward target farther column inside refJets => ?_⟩
  obtain ⟨ready₁, readyU⟩ := (RateThreshold.ready_append far₁ farU).mp target.1.2.2
  have target₁ : ChartTarget σ.oldFree A far₁ i z :=
    chartTarget_weaken target fun e he => List.mem_append_left _ he
  obtain ⟨covered, realCovered, close, logsAt, tagAt, growthAt⟩ :=
    jetsAt i sign j z usable upward target₁ farther column inside
  have cut : (A.test i).workingAnchor - Q.backstep < z.re := (A.test i).cut_lt_re_of_mem_room usable.1
  have height : |z.im| ≤ 1 := (roomHeight_le A usable.1).trans (low _ (late i z.re cut readyU))
  have CgBig : bound ≤ bound' + ((N - T : ℕ) : ℝ) * M :=
    (le_max_left _ _).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) M0))
  refine ⟨covered, realCovered, height, fun l r hr => ?_, logsAt, fun l p hp =>
    (close l p hp).trans (mul_le_mul_of_nonneg_right CgBig (pow_nonneg (abs_nonneg _) _)), tagAt, growthAt⟩
  have insideLine : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ (solvedDetermination G (A.test i) sign j).domain := by
    rw [vertical_line_eq]
    exact covered
  have vertical (w : ℝ) : (D₀ i).background ((z.re : ℂ) + Complex.I * (w : ℂ)) l =
      realTaylor N (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re w := by
    rw [hD₀]
    simp
  have closeLe : ∀ p ≤ 2, ‖realJet p (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background
      ((z.re : ℂ) + Complex.I * (w : ℂ)) l) z.im -
        realJet p (realTaylor T (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re) z.im‖ ≤
        bound' * |z.im| ^ (T + 1 - p) := fun p hp =>
    (close l p (le_min (hp.trans two) (hp.trans twoT))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
  exact backgroundGap_jets_le twoT insideLine vertical TN height bound'0 M0 (fun e lo hi => refJets e lo hi l) closeLe
    r hr

end SheetGraph

#print axioms SheetGraph.WindowJetRead.gaps

end Hilbert16.CleanRoom
