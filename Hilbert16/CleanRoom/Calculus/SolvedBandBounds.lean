import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.GermTransfer
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The sizes and the defects of a solved member on the bands

At read sheets the solved member is evaluated beyond a threshold in the rates and gaps. On every band its raw functions and those of
its backgrounds lie below the exponential of a multiple of the size of the band, and the backgrounds themselves below a constant.
The defects of all of them lie below a multiple of the defects of the band, at half of the old precision.
Source: `03-separation.tex:78–112,149–205`; `04-calculus.tex:46–77,90–158,1018–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.OrdinaryPacketPackages (sigmoidEvaluation)
open Hilbert16.CleanRoom.JointGrowth (SameGerms)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- The constant of a solved member at one old constant and one number of old derivatives. -/
def bandConstant (N : ℕ) (K : ℝ) : ℝ := (N + 1) * (2 * K) + N

theorem bandConstant_pos (N : ℕ) {K : ℝ} (K0 : 0 < K) : 0 < bandConstant N K := by
  unfold bandConstant
  positivity

variable {W : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b W ι)

/-- One label below the last depth at one point of its band. Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,95–127`. -/
theorem LabelsGrow.band {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {hA : clean = true → A.tree.array.IsPositive}
    {c K p : ℝ} {Y : Finset (Bool × PacketLabel m)} {t : Finset (OldItem m q)} {N N' : ℕ} (h : LabelsGrow A clean hA G c Y t N N')
    (K0 : 0 < K) (words : ∀ w ∈ W.derivatives, w.length ≤ N) {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
    (asked : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y) {g : LiftedFunction G.Lift (n + k)} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (same : g = liftedCut ((G.atDepth sign j.castSucc).pullback G.erase (labelRaw (contextSymbols S) A clean hA sign ⟨j.castSucc, α⟩)) U hU)
    {D : Set ℂ} (V : LiftedEvaluation g D (T.test i).input) {z : ℂ} (hz : z ∈ D) (one : 1 ≤ ownSize (T.test i) sign j z)
    (read : SheetRead (contextSymbols S) A clean t N' c K (bandSize T K i sign j z) (bandMass T K p i sign j z) sign j.castSucc V.lift
      ((T.test i).input z)) :
    PointBound W V z (Real.exp (bandConstant N' K * ownSize (T.test i) sign j z))
      (2 * (bandMass T K p i sign j z * Real.exp (bandConstant N' K * ownSize (T.test i) sign j z))) := by
  obtain ⟨far, hC, hs⟩ := band_number K0 one N'
  intro w hw
  exact h (sign, ⟨j.castSucc, α⟩) asked g U hU same D (T.test i).input V z hz K _ _ _ read
    (mul_nonneg K0.le (defectSize_nonneg _ _ _ _)) far hC hs w (words w hw)

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- The backgrounds of the solved core as pulled raw functions at kept labels. -/
theorem solved_background (sign : Bool) (j l : Fin m) : (solved).background sign j l =
    (G.atDepth sign j.castSucc).pullback G.erase
      (labelRaw (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) sign ⟨j.castSucc, 0⟩) :=
  congrArg ((G.atDepth sign j.castSucc).pullback G.erase) ((C.background_raw_identity sign j l).trans
    (labelRaw_kept (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) sign
      (x := ⟨j.castSucc, 0⟩) (Or.inr ⟨rfl, j, rfl⟩)).symm)

/-- The backgrounds over read sheets on which the old backgrounds are bounded. Source: `04-calculus.tex:59–71,95–127,494–537`. -/
theorem exists_flat_growth {c : ℝ} (c0 : 0 < c) (N : ℕ) : ∃ N', ∀ l sign (j : Fin m) (D' : Set ℂ) (input : ℂ → ComplexSpace (n + k))
    (V : LiftedEvaluation ((solved).background sign j l) D' input) (z : ℂ), z ∈ D' → ∀ K mass : ℝ, 0 < K →
      SheetRead (contextSymbols S) (C.backgroundAtlas l) true {.raw .main 0} N' c K K mass sign j.castSucc V.lift (input z) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp (bandConstant N' K) := by
  classical
  choose N' bounds using fun x : Fin m × Bool × Fin m => kept_growth (G := G) (contextSymbols S) (C.backgroundAtlas x.1) true
    (fun _ => C.background_positive x.1) c0 x.2.1 (x := ⟨x.2.2.castSucc, 0⟩) (Or.inr ⟨rfl, x.2.2, rfl⟩) N
  refine ⟨Finset.univ.sup N', fun l sign j D' input V z hz K mass K0 read w hw => ?_⟩
  have le : N' (l, sign, j) ≤ Finset.univ.sup N' := Finset.le_sup (Finset.mem_univ _)
  have le' : (N' (l, sign, j) : ℝ) ≤ (Finset.univ.sup N' : ℕ) := by exact_mod_cast le
  obtain ⟨far, hK, _⟩ := band_number (σ := 1) K0 le_rfl (Finset.univ.sup N')
  rw [mul_one] at far hK
  have up : Real.exp (bandConstant (Finset.univ.sup N') K / ((Finset.univ.sup N' : ℕ) + 1)) ≤
      Real.exp (bandConstant (Finset.univ.sup N') K / (N' (l, sign, j) + 1)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (bandConstant_pos _ K0).le (by positivity) (by linarith))
  exact bounds (l, sign, j) _ (solved_background D path C clean hC inside marks tag direction lists sign j l) D' input V z hz K K mass _
    (read.mono subset_rfl le le_rfl le_rfl le_rfl) (le'.trans far) (hK.trans up) (hK.trans up) w hw

/-- The backgrounds over read sheets of every order beyond one, on which the old backgrounds are bounded.
Source: `04-calculus.tex:59–71,95–127,494–537`. -/
theorem exists_flat_growth_ge {c : ℝ} (c0 : 0 < c) (N : ℕ) : ∃ N₀ : ℕ, ∀ N', N₀ ≤ N' → ∀ l sign (j : Fin m) (D' : Set ℂ)
    (input : ℂ → ComplexSpace (n + k)) (V : LiftedEvaluation ((solved).background sign j l) D' input) (z : ℂ), z ∈ D' →
      ∀ K mass : ℝ, 0 < K →
      SheetRead (contextSymbols S) (C.backgroundAtlas l) true {.raw .main 0} N' c K K mass sign j.castSucc V.lift (input z) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp (bandConstant N' K) := by
  classical
  choose N' bounds using fun x : Fin m × Bool × Fin m => kept_growth (G := G) (contextSymbols S) (C.backgroundAtlas x.1) true
    (fun _ => C.background_positive x.1) c0 x.2.1 (x := ⟨x.2.2.castSucc, 0⟩) (Or.inr ⟨rfl, x.2.2, rfl⟩) N
  refine ⟨Finset.univ.sup N', fun N'' hN'' l sign j D' input V z hz K mass K0 read w hw => ?_⟩
  have le : N' (l, sign, j) ≤ N'' := (Finset.le_sup (Finset.mem_univ _)).trans hN''
  have le' : (N' (l, sign, j) : ℝ) ≤ (N'' : ℕ) := by exact_mod_cast le
  obtain ⟨far, hK, _⟩ := band_number (σ := 1) K0 le_rfl N''
  rw [mul_one] at far hK
  have up : Real.exp (bandConstant N'' K / ((N'' : ℕ) + 1)) ≤ Real.exp (bandConstant N'' K / (N' (l, sign, j) + 1)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (bandConstant_pos _ K0).le (by positivity) (by linarith))
  exact bounds (l, sign, j) _ (solved_background D path C clean hC inside marks tag direction lists sign j l) D' input V z hz K K mass _
    (read.mono subset_rfl le le_rfl le_rfl le_rfl) (le'.trans far) (hK.trans up) (hK.trans up) w hw

variable {T}

/-- The evaluation of a solved member at the determinations of a family. Source: `03-separation.tex:78–112`; `04-calculus.tex:46–57,90–109`. -/
def solvedEvaluation (seed : ∀ i, PacketFlagEvaluation solved (T.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m}
    (common : CommonFar T H) (marked : ∀ i (z : ℂ), (T.test i).InWindow H z.re → MarkedAt solved (T.test i) (seed i).lift (last i) z) (i : ι) :
    PacketEvaluation solved (T.test i) :=
  markedEvaluation (sharpSeed D path C clean hC inside marks tag direction lists (seed i)) (last i) H (common.eventually_ready i) (marked i)

/-- The bands of an evaluated solved member. Source: `03-separation.tex:78–112,149–205`; `04-calculus.tex:46–77,90–158`. -/
structure BandEstimates (E : ∀ i, PacketEvaluation solved (T.test i)) (H : RateThreshold m) (c p : ℝ) : Prop where
  coverage : ∀ i (z : ℂ), (T.test i).InWindow H z.re → (T.test i).CoverAt (E i).domain (E i).backgroundRawDomain z
  raw : ∀ i sign (j : Fin m) (α : Space j.val), ∀ z ∈ (T.test i).admittedRegion H sign j .band,
    (T.test i).MainDemandAt W sign ⟨j.castSucc, α⟩ z → PointBound W ((E i).raw sign ⟨j.castSucc, α⟩) z
      (Real.exp (c * ownSize (T.test i) sign j z)) (c * defectSize ((T.test i).geometry.determination sign j) j p z)
  label : ∀ i sign (j : Fin m) (α : Space j.val) l, ∀ z ∈ (T.test i).admittedRegion H sign j .band,
    (T.test i).BackgroundDemandAt W l sign ⟨j.castSucc, α⟩ z → PointBound W ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩) z
      (Real.exp (c * ownSize (T.test i) sign j z)) (c * defectSize ((T.test i).geometry.determination sign j) j p z)
  background : ∀ i sign (j l : Fin m), ∀ z ∈ (T.test i).admittedRegion H sign j .band,
    PointBound W ((E i).background sign j l) z c (c * defectSize ((T.test i).geometry.determination sign j) j p z)
  backgrounds : BackgroundsBounded E H c

/-- The estimates on the bands from read sheets, beyond a level. Source: `03-separation.tex:78–112,149–205`;
`04-calculus.tex:46–77,90–158,905–1004,1018–1105`. -/
theorem exists_band_estimates {c : ℝ} (c0 : 0 < c) {Y Y' : Finset (Bool × PacketLabel m)} {t t' : Finset (OldItem m q)} {N N' : ℕ}
    (cover : ∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t)
    (cover' : ∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t')
    (grow : LabelsGrow C.toPacketAtlas clean hC G c Y t N N')
    (grow' : ∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N')
    (flat : ∀ l sign (j : Fin m) (D' : Set ℂ) (input : ℂ → ComplexSpace (n + k))
      (V : LiftedEvaluation ((solved).background sign j l) D' input) (z : ℂ), z ∈ D' → ∀ K mass : ℝ, 0 < K →
        SheetRead (contextSymbols S) (C.backgroundAtlas l) true {.raw .main 0} N' c K K mass sign j.castSucc V.lift (input z) →
          ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp (bandConstant N' K))
    (labels : LabelsOf W Y Y') (words : ∀ w ∈ W.derivatives, w.length ≤ N) (rooms : T.InAngularRooms) (order : m + 3 ≤ W.taylorOrder)
    (seed : ∀ i, PacketFlagEvaluation solved (T.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m} (common : CommonFar T H)
    {K p : ℝ} (K0 : 0 < K) (p0 : 0 < p) (pmark : ι → Bool → Fin m → G.Lift)
    (germs : ∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).belowSide → H.Ready (T.test i).path z.re →
      SameGerms solved sign j ((seed i).lift sign j) (pmark i sign j) ((T.test i).input z) ∧
        SameGerms solved sign j (pmark i sign j) ((seed i).lift sign j) ((T.test i).input z))
    (main : BandsRead C.toPacketAtlas clean T pmark t N' H c K (bandSize T K) (bandMass T K p))
    (back : ∀ l, BandsRead (C.backgroundAtlas l) true T pmark t' N' H c K (bandSize T K) (bandMass T K p))
    (bounded : ∀ l, BandsRead (C.backgroundAtlas l) true T pmark {.raw .main 0} N' H c K (fun _ _ _ _ => K) (bandMass T K p))
    (terminal : ∀ i, TerminalCovered D path C clean hC inside marks tag direction lists (T.test i) (last i) Y Y' H) :
    ∃ (marked : ∀ i (z : ℂ), (T.test i).InWindow H z.re → MarkedAt solved (T.test i) (seed i).lift (last i) z) (L c' : ℝ), 0 < c' ∧
      BandEstimates D path C clean hC inside marks tag direction lists (solvedEvaluation D path C clean hC inside marks tag direction lists
        seed last common marked) ⟨H.comparisons ++ (farThreshold m L).comparisons⟩ c' (p / 2) := by
  have marked : ∀ i (z : ℂ), (T.test i).InWindow H z.re → MarkedAt solved (T.test i) (seed i).lift (last i) z := fun i z hz =>
    (marked_of_reads D path C clean hC inside marks tag direction lists labels c0 cover cover' main back terminal i z hz).of_germs
      fun sign j below => (germs i sign j z below hz.2).2
  refine ⟨marked, ?_⟩
  have cont {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((T.test i).geometry.room sign j).belowSide) :
      ContinuousAt (T.test i).input z :=
    room_input_continuous (T.test i) hz.1
  have c10 := bandConstant_pos N' K0
  obtain ⟨L₁, C₁, C10, absorb⟩ := exists_absorption T rooms order p0 c10.le
  obtain ⟨L₂, large⟩ := exists_ownSize_large T rooms 1
  let c' : ℝ := bandConstant N' K + 2 * (K * C₁) + Real.exp (bandConstant N' K)
  have e0 := Real.exp_pos (bandConstant N' K)
  have one : bandConstant N' K ≤ c' := by
    dsimp only [c']
    linarith [mul_pos K0 C10]
  have two : 2 * (K * C₁) ≤ c' := by
    dsimp only [c']
    linarith
  have three : Real.exp (bandConstant N' K) ≤ c' := by
    dsimp only [c']
    linarith [mul_pos K0 C10]
  let H' : RateThreshold m := ⟨H.comparisons ++ (farThreshold m (max L₁ L₂)).comparisons⟩
  have split {i : ι} {x : ℝ} (h : H'.Ready (T.test i).path x) : H.Ready (T.test i).path x ∧ Far (T.test i).path (max L₁ L₂) x :=
    ⟨((RateThreshold.ready_append H (farThreshold m (max L₁ L₂))).mp h).1,
      farThreshold_ready ((RateThreshold.ready_append H (farThreshold m (max L₁ L₂))).mp h).2⟩
  -- one function on one band
  have point {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.test i).admittedRegion H' sign j .band)
      {g : LiftedFunction G.Lift (n + k)} {D' : Set ℂ} (V : LiftedEvaluation g D' (T.test i).input)
      (h : 1 ≤ ownSize (T.test i) sign j z → PointBound W V z (Real.exp (bandConstant N' K * ownSize (T.test i) sign j z))
        (2 * (bandMass T K p i sign j z * Real.exp (bandConstant N' K * ownSize (T.test i) sign j z)))) :
      PointBound W V z (Real.exp (c' * ownSize (T.test i) sign j z))
        (c' * defectSize ((T.test i).geometry.determination sign j) j (p / 2) z) := by
    have far := (split hz.2.2).2
    have own := (large i sign j z (BandRoom.belowSide_subset_domain _ hz.1) (far.mono (le_max_right _ _))).2
    have d0 := defectSize_nonneg ((T.test i).geometry.determination sign j) j (p / 2) z
    intro w hw
    obtain ⟨size, mass⟩ := h own w hw
    refine ⟨size.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right one (zero_le_one.trans own))), fun e => (mass e).trans ?_⟩
    have key := absorb i sign j z hz.1 (far.mono (le_max_left _ _))
    calc 2 * (bandMass T K p i sign j z * Real.exp (bandConstant N' K * ownSize (T.test i) sign j z))
        = 2 * (K * (Real.exp (bandConstant N' K * ownSize (T.test i) sign j z) *
            defectSize ((T.test i).geometry.determination sign j) j p z)) := by
          unfold bandMass
          ring
      _ ≤ 2 * (K * (C₁ * defectSize ((T.test i).geometry.determination sign j) j (p / 2) z)) := by gcongr
      _ = 2 * (K * C₁) * defectSize ((T.test i).geometry.determination sign j) j (p / 2) z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right two d0
  refine ⟨max L₁ L₂, c', by positivity, ⟨fun i z hz => ?_, fun i sign j α z hz demand => ?_, fun i sign j α l z hz demand => ?_,
    fun i sign j l z hz => ?_, fun i sign j l z hz ready w hw => ?_⟩⟩
  · exact markedEvaluation_cover _ _ H (common.eventually_ready i) (marked i) ⟨hz.1, (split hz.2).1⟩
  · have cov := (markedEvaluation_cover (sharpSeed D path C clean hC inside marks tag direction lists (seed i)) (last i) H
      (common.eventually_ready i) (marked i) ⟨hz.2.1, (split hz.2.2).1⟩).1 sign ⟨j.castSucc, α⟩ demand
    let V := (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).raw sign ⟨j.castSucc, α⟩
    have vl : V.lift = (seed i).lift sign j := labelMark_band (seed i).lift (last i) sign j α
    obtain ⟨V', lift', inV', jets⟩ := exists_relift V cov (cont hz.1) (t := pmark i sign j)
      (by rw [vl]; exact (germs i sign j z hz.1 (split hz.2.2).1).1.raw _ rfl)
    refine point hz V fun own => (grow.band T K0 words (labels.main sign _ (requested_of_demand demand))
      (leafRoom_open (fun sign ν => ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain_open) sign ⟨j.castSucc, α⟩) rfl V' inV'
        own ?_).of_jets jets
    have read := main i sign j z hz.1 (split hz.2.2).1
    beta_reduce at read
    rw [lift']
    exact read
  · obtain ⟨v, hv, side, node, lab, owned, region⟩ := demand
    have cov := (markedEvaluation_cover (sharpSeed D path C clean hC inside marks tag direction lists (seed i)) (last i) H
      (common.eventually_ready i) (marked i) ⟨hz.2.1, (split hz.2.2).1⟩).2 v hv l node owned region
    have asked := labels.background v hv l node owned
    rw [side, lab] at cov asked
    let V := (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).backgroundRaw l sign
      ⟨j.castSucc, α⟩
    have vl : V.lift = (seed i).lift sign j := labelMark_band (seed i).lift (last i) sign j α
    obtain ⟨V', lift', inV', jets⟩ := exists_relift V cov (cont hz.1) (t := pmark i sign j)
      (by rw [vl]; exact (germs i sign j z hz.1 (split hz.2.2).1).1.backgroundRaw l _ rfl)
    refine point hz V fun own => ((grow' l).band T K0 words asked
      (leafRoom_open (fun sign ν => ((backgroundLabels G C l).coefficient sign ν).domain_open) sign ⟨j.castSucc, α⟩) rfl V' inV'
        own ?_).of_jets jets
    have read := back l i sign j z hz.1 (split hz.2.2).1
    beta_reduce at read
    rw [lift']
    exact read
  · have room := BandRoom.belowSide_subset_domain _ hz.1
    have flatRead := bounded l i sign j z hz.1 (split hz.2.2).1
    have read := back l i sign j z hz.1 (split hz.2.2).1
    beta_reduce at flatRead read
    obtain ⟨V', lift', inV', jets⟩ := exists_relift ((seed i).background sign j l) room (cont hz.1) (t := pmark i sign j)
      (by rw [(seed i).background_lift sign j l]; exact (germs i sign j z hz.1 (split hz.2.2).1).1.background l)
    rw [← lift'] at flatRead read
    intro w hw
    refine ⟨by
      show ‖((seed i).background sign j l).jet w z‖ ≤ _
      rw [← jets w]
      exact (flat l sign j _ _ V' z inV' K _ K0 flatRead w (words w hw)).trans three, ?_⟩
    have full : (solved).background sign j l = liftedCut ((G.atDepth sign j.castSucc).pullback G.erase
        (labelRaw (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) sign ⟨j.castSucc, 0⟩)) univ isOpen_univ :=
      (solved_background D path C clean hC inside marks tag direction lists sign j l).trans (liftedCut_eq_self _ isOpen_univ rfl).symm
    exact (point hz ((seed i).background sign j l)
      (fun own => ((grow' l).band T K0 words (labels.zero sign j) isOpen_univ full V' inV' own read).of_jets jets) w hw).2
  · have flatRead := bounded l i sign j z hz (split ready).1
    beta_reduce at flatRead
    obtain ⟨V', lift', inV', jets⟩ := exists_relift ((seed i).background sign j l) (BandRoom.belowSide_subset_domain _ hz) (cont hz)
      (t := pmark i sign j) (by rw [(seed i).background_lift sign j l]; exact (germs i sign j z hz (split ready).1).1.background l)
    rw [← lift'] at flatRead
    have long : w.length ≤ N := hw.trans (Finset.sup_le fun w hw => words w hw)
    show ‖((seed i).background sign j l).jet w z‖ ≤ _
    rw [← jets w]
    exact (flat l sign j _ _ V' z inV' K _ K0 flatRead w long).trans three

end Core

#print axioms exists_flat_growth
#print axioms exists_flat_growth_ge
#print axioms exists_band_estimates

end Hilbert16.CleanRoom.Series
