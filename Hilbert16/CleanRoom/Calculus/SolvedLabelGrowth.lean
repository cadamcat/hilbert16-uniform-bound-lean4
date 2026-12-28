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
import Hilbert16.CleanRoom.Calculus.GermTransfer
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SolvedBandBounds
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Fixed growth constants and quiet columns of a solved member

When the sheets of a family are read at one fixed old growth constant, the labels of a smaller request grow at one constant which
is known before the family: the other constants of the reads are absorbed by the size of the band beyond a threshold. Above an
input where the old raw functions have no exceptional growth the solved ones have none. A column all of whose windows lie above
such inputs is safe.
Source: `03-separation.tex:93–112,149–172`; `04-calculus.tex:59–71,95–127,288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- The new growth constant at one old one. -/
def growthConstant (N : ℕ) (κ : ℝ) : ℝ := (N + 1) * κ + N

theorem growthConstant_pos (N : ℕ) {κ : ℝ} (κ0 : 0 < κ) : 0 < growthConstant N κ := by
  unfold growthConstant
  positivity

theorem growthConstant_mono {N N' : ℕ} (order : N ≤ N') {κ κ' : ℝ} (nonnegative : 0 ≤ κ) (bound : κ ≤ κ') :
    growthConstant N κ ≤ growthConstant N' κ' := by
  have castOrder : (N : ℝ) ≤ N' := by exact_mod_cast order
  unfold growthConstant
  gcongr

theorem bandSize_le_exp {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    {K κ : ℝ} (K0 : 0 ≤ K) (bound : 2 * K ≤ κ) {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (one : 1 ≤ ownSize (A.test i) sign j z) :
    bandSize A K i sign j z ≤ Real.exp (κ * ownSize (A.test i) sign j z) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right bound (zero_le_one.trans one)
  have hK := mul_le_mul_of_nonneg_left one K0
  linarith

variable {W : PacketRequest m n k b}

/-- One label below the last depth at one point, at any size which is at least one. Source: `04-calculus.tex:59–71,95–127`. -/
theorem LabelsGrow.point {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {hA : clean = true → A.tree.array.IsPositive}
    {c : ℝ} {Y : Finset (Bool × PacketLabel m)} {t : Finset (OldItem m q)} {N N' : ℕ} (h : LabelsGrow A clean hA G c Y t N N')
    (words : ∀ w ∈ W.derivatives, w.length ≤ N) {sign : Bool} {j : Fin m} {α : Space j.val}
    (asked : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y) {g : LiftedFunction G.Lift (n + k)} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (same : g = liftedCut ((G.atDepth sign j.castSucc).pullback G.erase (labelRaw (contextSymbols S) A clean hA sign ⟨j.castSucc, α⟩)) U hU)
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)} (V : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D) {κ σ C size mass : ℝ} (κ0 : 0 < κ)
    (one : 1 ≤ σ) (hC : C ≤ Real.exp (κ * σ)) (hs : size ≤ Real.exp (κ * σ)) (mass0 : 0 ≤ mass)
    (read : SheetRead (contextSymbols S) A clean t N' c C size mass sign j.castSucc V.lift (input z)) :
    PointBound W V z (Real.exp (growthConstant N' κ * σ)) (2 * (mass * Real.exp (growthConstant N' κ * σ))) := by
  have N0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg N'
  have key : κ * σ ≤ growthConstant N' κ * σ / (N' + 1) := by
    rw [le_div_iff₀ (by positivity)]
    unfold growthConstant
    nlinarith [mul_nonneg N0 (zero_le_one.trans one)]
  have far : (N' : ℝ) ≤ growthConstant N' κ * σ := by
    unfold growthConstant
    nlinarith [mul_nonneg N0 (sub_nonneg.mpr one), mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ N' + 1) κ0.le) (zero_le_one.trans one)]
  have up := Real.exp_le_exp.mpr key
  intro w hw
  exact h (sign, ⟨j.castSucc, α⟩) asked g U hU same D input V z hz C size mass _ read mass0 far (hC.trans up) (hs.trans up) w (words w hw)

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

variable {D path C clean hC inside marks tag direction lists} {T : PacketTest F n b W}

/-- A raw function of an evaluated solved member at a point of its band over a read sheet. -/
theorem main_point {E : PacketEvaluation solved T} {c : ℝ} {Y : Finset (Bool × PacketLabel m)} {t : Finset (OldItem m q)} {N N' : ℕ}
    (grow : LabelsGrow C.toPacketAtlas clean hC G c Y t N N') {Q : PacketRequest m n k b} (words : ∀ w ∈ Q.derivatives, w.length ≤ N)
    {sign : Bool} {j : Fin m} {α : Space j.val} (asked : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y) {z : ℂ}
    (hz : z ∈ E.domain sign ⟨j.castSucc, α⟩) {κ σ C₀ size mass : ℝ} (κ0 : 0 < κ) (one : 1 ≤ σ) (h0 : C₀ ≤ Real.exp (κ * σ))
    (hs : size ≤ Real.exp (κ * σ)) (mass0 : 0 ≤ mass)
    (read : SheetRead (contextSymbols S) C.toPacketAtlas clean t N' c C₀ size mass sign j.castSucc (E.lift sign j) (T.input z)) :
    ∀ w ∈ Q.derivatives, logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet w z) ≤ growthConstant N' κ * σ := by
  rw [← E.raw_lift sign j α] at read
  intro w hw
  exact logPlusNorm_le_of_exp (mul_nonneg (growthConstant_pos N' κ0).le (zero_le_one.trans one)) (grow.point words asked
    (leafRoom_open (fun sign ν => ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain_open) sign ⟨j.castSucc, α⟩) rfl
    (E.raw sign ⟨j.castSucc, α⟩) hz κ0 one h0 hs mass0 read w hw).1

/-- A raw function of a background of an evaluated solved member at a point of its band over a read sheet. -/
theorem back_point {E : PacketEvaluation solved T} {c : ℝ} {l : Fin m} {Y' : Finset (Bool × PacketLabel m)} {t' : Finset (OldItem m q)} {N N' : ℕ}
    (grow : LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N') {Q : PacketRequest m n k b}
    (words : ∀ w ∈ Q.derivatives, w.length ≤ N) {sign : Bool} {j : Fin m} {α : Space j.val}
    (asked : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y') {z : ℂ} (hz : z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩)
    {κ σ C₀ size mass : ℝ} (κ0 : 0 < κ) (one : 1 ≤ σ) (h0 : C₀ ≤ Real.exp (κ * σ)) (hs : size ≤ Real.exp (κ * σ)) (mass0 : 0 ≤ mass)
    (read : SheetRead (contextSymbols S) (C.backgroundAtlas l) true t' N' c C₀ size mass sign j.castSucc (E.lift sign j) (T.input z)) :
    ∀ w ∈ Q.derivatives, logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ growthConstant N' κ * σ := by
  rw [← E.backgroundRaw_lift l sign j α] at read
  intro w hw
  exact logPlusNorm_le_of_exp (mul_nonneg (growthConstant_pos N' κ0).le (zero_le_one.trans one)) (grow.point words asked
    (leafRoom_open (fun sign ν => ((backgroundLabels G C l).coefficient sign ν).domain_open) sign ⟨j.castSucc, α⟩) rfl
    (E.backgroundRaw l sign ⟨j.castSucc, α⟩) hz κ0 one h0 hs mass0 read w hw).1

/-! ### Fixed constants -/

theorem mainDemand_refines {Q : PacketRequest m n k b} (h : Q.Refines W) {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (demand : T.MainDemandAt Q sign α z) : T.MainDemandAt W sign α z := by
  rcases demand with ⟨j, β, e, asked, region⟩ | ⟨v, hv, rest⟩
  · exact Or.inl ⟨j, β, e, h.1 asked, region⟩
  · exact Or.inr ⟨v, h.2.2.2.1 v hv, rest⟩

variable {ι : Type} {A : ControlledPacketTests F b W ι}

/-- The growth of the labels of a smaller request at a constant which is known before the family.
Source: `03-separation.tex:93–112`; `04-calculus.tex:59–71,95–127,288–304`. -/
theorem label_growth_of_reads_at {E : ∀ i, PacketEvaluation solved (A.test i)} {Q : PacketRequest m n k b} (refines : Q.Refines W) {c : ℝ} {Y Y' : Finset (Bool × PacketLabel m)}
    {t t' : Finset (OldItem m q)} {N N' : ℕ} (grow : LabelsGrow C.toPacketAtlas clean hC G c Y t N N')
    (grow' : ∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N') (labels : LabelsOf Q Y Y')
    (words : ∀ w ∈ Q.derivatives, w.length ≤ N) (rooms : A.InAngularRooms) {H : RateThreshold m} (common : CommonFar A H)
    (coverage : ∀ i (z : ℂ), (A.test i).InWindow H z.re → (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    {κ C₀ : ℝ} (κ1 : 1 ≤ κ) {mass mass' : ι → Bool → Fin m → ℂ → ℝ} (mass0 : ∀ i sign j z, 0 ≤ mass i sign j z)
    (mass0' : ∀ i sign j z, 0 ≤ mass' i sign j z)
    (mark : ι → Bool → Fin m → G.Lift)
    (germs : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
      SameGerms solved sign j ((E i).lift sign j) (mark i sign j) ((A.test i).input z))
    {size : ι → Bool → Fin m → ℂ → ℝ}
    (sizeBound : ∀ i sign j z, 1 ≤ ownSize (A.test i) sign j z → size i sign j z ≤ Real.exp (κ * ownSize (A.test i) sign j z))
    (main : BandsRead C.toPacketAtlas clean A mark t N' H c C₀ size mass)
    (back : ∀ l, BandsRead (C.backgroundAtlas l) true A mark t' N' H c C₀ size mass') :
    ∃ H, CommonFar A H ∧ PacketLabelGrowthAt A E Q H (growthConstant N' κ) := by
  obtain ⟨L, large⟩ := exists_ownSize_large A rooms (max 1 C₀)
  have κ0 : 0 < κ := zero_lt_one.trans_le κ1
  have c0 := growthConstant_pos N' κ0
  let H' : RateThreshold m := ⟨H.comparisons ++ (farThreshold m L).comparisons⟩
  have split {i : ι} {x : ℝ} (h : H'.Ready (A.test i).path x) : H.Ready (A.test i).path x ∧ Far (A.test i).path L x :=
    ⟨((RateThreshold.ready_append H (farThreshold m L)).mp h).1, farThreshold_ready ((RateThreshold.ready_append H (farThreshold m L)).mp h).2⟩
  have own {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).belowSide) (ready : H'.Ready (A.test i).path z.re) :
      1 ≤ ownSize (A.test i) sign j z ∧ C₀ ≤ Real.exp (κ * ownSize (A.test i) sign j z) := by
    have h := (large i sign j z (BandRoom.belowSide_subset_domain _ hz) (split ready).2).2
    have one := (le_max_left _ _).trans h
    refine ⟨one, ((le_max_right _ _).trans h).trans (((lt_add_one _).le.trans (Real.add_one_le_exp _)).trans (Real.exp_le_exp.mpr ?_))⟩
    exact le_mul_of_one_le_left (zero_le_one.trans one) κ1
  have mainAt {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
      (window : (A.test i).InWindow H' z.re) (demand : (A.test i).MainDemandAt Q sign ⟨j.castSucc, α⟩ z) :
      ∀ w ∈ Q.derivatives, logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ growthConstant N' κ * ownSize (A.test i) sign j z := by
    obtain ⟨one, big⟩ := own hz window.2
    have ready := (split window.2).1
    have dom := (coverage i z ⟨window.1, ready⟩).1 sign _ (mainDemand_refines refines demand)
    let V := (E i).raw sign ⟨j.castSucc, α⟩
    have markSame : SameGermAt ((solved).raw sign ⟨j.castSucc, α⟩) V.lift (mark i sign j) ((A.test i).input z) := by
      rw [show V.lift = (E i).lift sign j from (E i).raw_lift sign j α]
      exact (germs i sign j z hz ready).raw _ rfl
    obtain ⟨V', lift', dom', jets⟩ := exists_relift V dom (room_input_continuous (A.test i) hz.1) markSame
    have read := main i sign j z hz ready
    intro w hw
    change logPlusNorm (V.jet w z) ≤ _
    rw [← jets w]
    refine logPlusNorm_le_of_exp (mul_nonneg c0.le (zero_le_one.trans one)) (grow.point words
      (labels.main sign _ (requested_of_demand demand))
      (leafRoom_open (fun sign ν => ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain_open) sign ⟨j.castSucc, α⟩)
      rfl V' dom' κ0 one big (sizeBound i sign j z one) (mass0 i sign j z) ?_ w hw).1
    rw [lift']
    exact read
  have backAt {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
      (window : (A.test i).InWindow H' z.re) (demand : (A.test i).BackgroundDemandAt Q l sign ⟨j.castSucc, α⟩ z) :
      ∀ w ∈ Q.derivatives, logPlusNorm (((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤
        growthConstant N' κ * ownSize (A.test i) sign j z := by
    obtain ⟨one, big⟩ := own hz window.2
    obtain ⟨v, hv, side, node, lab, owned, region⟩ := demand
    have asked := labels.background v hv l node owned
    have dom := (coverage i z ⟨window.1, (split window.2).1⟩).2 v (refines.2.2.2.1 v hv) l node owned region
    rw [side, lab] at asked dom
    have ready := (split window.2).1
    let V := (E i).backgroundRaw l sign ⟨j.castSucc, α⟩
    have markSame : SameGermAt (((solved).backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) V.lift (mark i sign j) ((A.test i).input z) := by
      rw [show V.lift = (E i).lift sign j from (E i).backgroundRaw_lift l sign j α]
      exact (germs i sign j z hz ready).backgroundRaw l _ rfl
    obtain ⟨V', lift', dom', jets⟩ := exists_relift V dom (room_input_continuous (A.test i) hz.1) markSame
    have read := back l i sign j z hz ready
    intro w hw
    change logPlusNorm (V.jet w z) ≤ _
    rw [← jets w]
    refine logPlusNorm_le_of_exp (mul_nonneg c0.le (zero_le_one.trans one)) ((grow' l).point words
      asked (leafRoom_open (fun sign ν => ((backgroundLabels G C l).coefficient sign ν).domain_open) sign ⟨j.castSucc, α⟩)
      rfl V' dom' κ0 one big (sizeBound i sign j z one) (mass0' i sign j z) ?_ w hw).1
    rw [lift']
    exact read
  have up (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : growthConstant N' κ * ownSize (A.test i) sign j z ≤
      growthConstant N' κ * (((A.test i).geometry.determination sign j).scale j z).re +
        growthConstant N' κ * (A.test i).path.enteringExceptional j := ownSize_le (A.test i) sign j z c0.le
  refine ⟨H', (common.append (farThreshold_common A L)), ⟨fun i sign j α w hw z hz => ?_, fun i sign j α w hw z hz demand => ?_,
    fun i sign j α l _ w hw z hz window demand => ?_, fun i sign j α l _ w hw z hz window demand => ?_⟩⟩
  · exact (mainAt hz.1.1 hz.1.2 hz.2 w hw).trans (up i sign j z)
  · exact (mainAt (BandRoom.fringe_subset_belowSide _ hz.1) hz.2 demand w hw).trans_eq (by rw [ownSize_fringe (A.test i) hz.1])
  · exact (backAt hz window demand w hw).trans (up i sign j z)
  · exact (backAt (BandRoom.fringe_subset_belowSide _ hz) window demand w hw).trans_eq (by rw [ownSize_fringe (A.test i) hz])

/-! ### Quiet inputs -/

theorem label_growth_of_reads {E : ∀ i, PacketEvaluation solved (A.test i)} {Q : PacketRequest m n k b} (refines : Q.Refines W) {c : ℝ} {Y Y' : Finset (Bool × PacketLabel m)}
    {t t' : Finset (OldItem m q)} {N N' : ℕ} (grow : LabelsGrow C.toPacketAtlas clean hC G c Y t N N')
    (grow' : ∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N') (labels : LabelsOf Q Y Y')
    (words : ∀ w ∈ Q.derivatives, w.length ≤ N) (rooms : A.InAngularRooms) {H : RateThreshold m} (common : CommonFar A H)
    (coverage : ∀ i (z : ℂ), (A.test i).InWindow H z.re → (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    {κ C₀ : ℝ} (κ1 : 1 ≤ κ) {mass mass' : ι → Bool → Fin m → ℂ → ℝ} (mass0 : ∀ i sign j z, 0 ≤ mass i sign j z)
    (mass0' : ∀ i sign j z, 0 ≤ mass' i sign j z)
    (mark : ι → Bool → Fin m → G.Lift)
    (germs : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
      SameGerms solved sign j ((E i).lift sign j) (mark i sign j) ((A.test i).input z))
    (main : BandsRead C.toPacketAtlas clean A mark t N' H c C₀ (fun i sign j z => Real.exp (κ * ownSize (A.test i) sign j z)) mass)
    (back : ∀ l, BandsRead (C.backgroundAtlas l) true A mark t' N' H c C₀
      (fun i sign j z => Real.exp (κ * ownSize (A.test i) sign j z)) mass') :
    PacketLabelGrowth A E Q (growthConstant N' κ) := by
  obtain ⟨far, ready, bounds⟩ := label_growth_of_reads_at refines grow grow' labels words rooms common coverage
    κ1 mass0 mass0' mark germs (fun _ _ _ _ _ => le_rfl) main back
  exact ⟨far, ready.expressions, bounds⟩

/-- The sheet of one band is read without an exceptional constant at the
point in question. Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
def QuietReadAt (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool) (T : PacketTest F n b W) (mark : Bool → Fin m → G.Lift)
    (t : Finset (OldItem m q)) (N : ℕ) (c K : ℝ) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  ∃ mass, 0 ≤ mass ∧ SheetRead (contextSymbols S) A clean t N c K
    (Real.exp (K * ((T.geometry.determination sign j).scale j z).re + K)) mass sign j.castSucc (mark sign j) (T.input z)

/-- At a safe time each below-side band is read without its exceptional constant.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
def QuietRead (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool) (T : PacketTest F n b W) (mark : Bool → Fin m → G.Lift)
    (t : Finset (OldItem m q)) (N : ℕ) (c K : ℝ) (z : ℂ) : Prop :=
  ∀ sign j, z ∈ (T.geometry.room sign j).belowSide → QuietReadAt A clean T mark t N c K sign j z

end Core

/-- Growth of the requested raws at a point in one band. On an active
entering window only this band's factors have the improved bound.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
structure ColumnGrowthAtBand {T' : Type} {K' : PacketCore T' F n b} {T : PacketTest F n b W}
    (E : PacketEvaluation K' T) (K : ℝ) (sign : Bool) (j : Fin m) (z : ℂ) : Prop where
  raw : ∀ (α : Space j.val), ∀ word ∈ W.derivatives,
    T.MainDemandAt W sign ⟨j.castSucc, α⟩ z → z ∈ E.domain sign ⟨j.castSucc, α⟩ →
    logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤ K * ((T.geometry.determination sign j).scale j z).re
  background : ∀ (α : Space j.val) l, RequestedBackgroundLabel W sign j α l → ∀ word ∈ W.derivatives,
    T.BackgroundDemandAt W l sign ⟨j.castSucc, α⟩ z → z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, α⟩ →
    logPlusNorm ((E.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ K * ((T.geometry.determination sign j).scale j z).re

section Core

variable {D : PullRoom G} {Mark : Type} {path : G.Lift → Mark} {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool}
  {hC : clean = true → C.tree.array.IsPositive}
  {inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain}
  {marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)}
  {tag : G.Lift} {direction : Fin (n + k)} {lists : ItemDomainLists m n b}

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- Over a read sheet the solved member has the improved growth in that band.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
theorem column_growth_at_band_of_reads {T : PacketTest F n b W} {E : PacketEvaluation solved T} {c : ℝ}
    {Y Y' : Finset (Bool × PacketLabel m)} {t t' : Finset (OldItem m q)} {N N' : ℕ}
    (grow : LabelsGrow C.toPacketAtlas clean hC G c Y t N N')
    (grow' : ∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N')
    (labels : LabelsOf W Y Y') (words : ∀ w ∈ W.derivatives, w.length ≤ N) {K : ℝ} (K0 : 0 < K)
    {sign : Bool} {j : Fin m} {z : ℂ} (one : 1 ≤ ((T.geometry.determination sign j).scale j z).re)
    (main : QuietReadAt C.toPacketAtlas clean T E.lift t N' c K sign j z)
    (back : ∀ l, QuietReadAt (C.backgroundAtlas l) true T E.lift t' N' c K sign j z) :
    ColumnGrowthAtBand E (growthConstant N' (2 * K)) sign j z := by
  have two : 0 < 2 * K := by linarith
  let σ := ((T.geometry.determination sign j).scale j z).re
  have large : K ≤ Real.exp (2 * K * σ) :=
    ((lt_add_one K).le.trans (Real.add_one_le_exp K)).trans (Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left one K0.le]))
  have size : Real.exp (K * σ + K) ≤ Real.exp (2 * K * σ) := Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left one K0.le])
  refine ⟨fun α w hw demand dom => ?_, fun α l asked w hw _ dom => ?_⟩
  · obtain ⟨mass, mass0, read⟩ := main
    exact main_point grow words (labels.main sign _ (requested_of_demand demand)) dom two one large size mass0 read w hw
  · obtain ⟨mass, mass0, read⟩ := back l
    obtain ⟨v, hv, side, node, lab, owned⟩ := asked
    have listed := labels.background v hv l node owned
    rw [side, lab] at listed
    exact back_point (grow' l) words listed dom two one large size mass0 read w hw

/-- The quiet sheet at the mark of the path pays the column at an
arbitrary seed lift once their raw germs agree. -/
theorem column_growth_at_band_of_marked_reads {T : PacketTest F n b W} {E : PacketEvaluation solved T} {c : ℝ}
    {Y Y' : Finset (Bool × PacketLabel m)} {t t' : Finset (OldItem m q)} {N N' : ℕ}
    (grow : LabelsGrow C.toPacketAtlas clean hC G c Y t N N')
    (grow' : ∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N')
    (labels : LabelsOf W Y Y') (words : ∀ w ∈ W.derivatives, w.length ≤ N) {K : ℝ} (K0 : 0 < K)
    {sign : Bool} {j : Fin m} {z : ℂ} (below : z ∈ (T.geometry.room sign j).belowSide)
    (one : 1 ≤ ((T.geometry.determination sign j).scale j z).re)
    (mark : Bool → Fin m → G.Lift) (germs : SameGerms solved sign j (E.lift sign j) (mark sign j) (T.input z))
    (main : QuietReadAt C.toPacketAtlas clean T mark t N' c K sign j z)
    (back : ∀ l, QuietReadAt (C.backgroundAtlas l) true T mark t' N' c K sign j z) :
    ColumnGrowthAtBand E (growthConstant N' (2 * K)) sign j z := by
  have cont := room_input_continuous T below.1
  have two : 0 < 2 * K := by linarith
  let σ := ((T.geometry.determination sign j).scale j z).re
  have large : K ≤ Real.exp (2 * K * σ) :=
    ((lt_add_one K).le.trans (Real.add_one_le_exp K)).trans
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left one K0.le]))
  have small : Real.exp (K * σ + K) ≤ Real.exp (2 * K * σ) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left one K0.le])
  refine ⟨fun α w hw demand dom => ?_, fun α l asked w hw _ dom => ?_⟩
  · let V := E.raw sign ⟨j.castSucc, α⟩
    have same : SameGermAt ((solved).raw sign ⟨j.castSucc, α⟩) V.lift (mark sign j) (T.input z) := by
      rw [show V.lift = E.lift sign j from E.raw_lift sign j α]
      exact germs.raw _ rfl
    obtain ⟨V', lift', dom', jets⟩ := exists_relift V dom cont same
    obtain ⟨mass, nonneg, read⟩ := main
    rw [← lift'] at read
    change logPlusNorm (V.jet w z) ≤ _
    rw [← jets w]
    exact logPlusNorm_le_of_exp (mul_nonneg (growthConstant_pos N' two).le (zero_le_one.trans one))
      (grow.point words (labels.main sign _ (requested_of_demand demand))
        (leafRoom_open (fun sign ν => ((scalarLabels G C.toPacketAtlas clean hC).coefficient sign ν).domain_open) sign ⟨j.castSucc, α⟩)
        rfl V' dom' two one large small nonneg read w hw).1
  · let V := E.backgroundRaw l sign ⟨j.castSucc, α⟩
    have same : SameGermAt (((solved).backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) V.lift (mark sign j) (T.input z) := by
      rw [show V.lift = E.lift sign j from E.backgroundRaw_lift l sign j α]
      exact germs.backgroundRaw l _ rfl
    obtain ⟨V', lift', dom', jets⟩ := exists_relift V dom cont same
    obtain ⟨mass, nonneg, read⟩ := back l
    obtain ⟨v, hv, side, node, lab, owned⟩ := asked
    have listed := labels.background v hv l node owned
    rw [side, lab] at listed
    rw [← lift'] at read
    change logPlusNorm (V.jet w z) ≤ _
    rw [← jets w]
    exact logPlusNorm_le_of_exp (mul_nonneg (growthConstant_pos N' two).le (zero_le_one.trans one))
      ((grow' l).point words listed
        (leafRoom_open (fun sign ν => ((backgroundLabels G C l).coefficient sign ν).domain_open) sign ⟨j.castSucc, α⟩)
        rfl V' dom' two one large small nonneg read w hw).1

/-- Above a quiet input the solved member has no exceptional growth.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
theorem column_growth_of_reads {T : PacketTest F n b W} {E : PacketEvaluation solved T} {c : ℝ} {Y Y' : Finset (Bool × PacketLabel m)}
    {t t' : Finset (OldItem m q)} {N N' : ℕ} (grow : LabelsGrow C.toPacketAtlas clean hC G c Y t N N')
    (grow' : ∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N') (labels : LabelsOf W Y Y')
    (words : ∀ w ∈ W.derivatives, w.length ≤ N) {K : ℝ} (K0 : 0 < K) {z : ℂ}
    (one : ∀ sign j, z ∈ (T.geometry.room sign j).belowSide → 1 ≤ ((T.geometry.determination sign j).scale j z).re)
    (main : QuietRead C.toPacketAtlas clean T E.lift t N' c K z)
    (back : ∀ l, QuietRead (C.backgroundAtlas l) true T E.lift t' N' c K z) :
    ColumnGrowth W E (growthConstant N' (2 * K)) z := by
  have atBand sign j below : ColumnGrowthAtBand E (growthConstant N' (2 * K)) sign j z :=
    column_growth_at_band_of_reads grow grow' labels words K0 (one sign j below) (main sign j below) (fun l => back l sign j below)
  exact ⟨fun sign j α w hw below => (atBand sign j below).raw α w hw,
    fun sign j α l asked w hw below => (atBand sign j below).background α l asked w hw⟩

end Core

/-- The ordinary safe column needs every band at its own time. An active
entering window asks only the owning band in the predecessor's collar.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
theorem safeColumn_of_band_growth {T' : Type} {K' : PacketCore T' F n b} {T : PacketTest F n b W} {E : PacketEvaluation K' T}
    {H : RateThreshold m} {K x : ℝ} (coverage : ∀ z : ℂ, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z)
    (column : ∀ z : ℂ, T.InWindow H z.re → z.re = x → ColumnGrowth W E K z)
    (entering : ∀ sign (j : Fin m) (positive : 0 < j.val) (z : ℂ), T.InWindow H z.re →
      T.path.scale j x / Real.rpow (T.path.referenceLog j x) (T.geometry.sidePower + 3) < T.path.enteringExceptional j →
      z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      |T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re - T.path.referenceLog ⟨j.val - 1, by omega⟩ x| ≤
        W.collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
      ColumnGrowthAtBand E K sign j z) : SafeColumn E H K x := by
  have dom {sign : Bool} {α : PacketLabel m} {l : Fin m} {z : ℂ} (window : T.InWindow H z.re)
      (demand : T.BackgroundDemandAt W l sign α z) : z ∈ E.backgroundRawDomain l sign α := by
    obtain ⟨v, hv, side, node, lab, owned, region⟩ := demand
    have h := (coverage z window).2 v hv l node owned region
    rwa [side, lab] at h
  exact
  { growth := fun sign j α w hw z hz e window demand =>
      (column z window e).raw sign j α w hw hz demand ((coverage z window).1 _ _ demand)
    entering := fun sign j pos α large w hw z collar _ window demand near =>
      (entering sign j pos z window large collar near).raw α w hw demand ((coverage z window).1 _ _ demand)
    background_growth := fun sign j α l asked w hw z hz e window demand =>
      (column z window e).background sign j α l asked w hw hz demand (dom window demand)
    background_entering := fun sign j pos α l asked large w hw z collar _ window demand near =>
      (entering sign j pos z window large collar near).background α l asked w hw demand (dom window demand) }

/-- A column all of whose windows lie above quiet inputs is safe.
Source: `03-separation.tex:149–172`. -/
theorem safeColumn_of_growth {T' : Type} {K' : PacketCore T' F n b} {T : PacketTest F n b W} {E : PacketEvaluation K' T}
    {H : RateThreshold m} {K x : ℝ} (coverage : ∀ z : ℂ, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z)
    (quiet : ∀ z : ℂ, T.InWindow H z.re → ColumnWindow T W.collarWindowConstant x z.re → ColumnGrowth W E K z) : SafeColumn E H K x := by
  refine safeColumn_of_band_growth coverage (fun z ready same => quiet z ready (Or.inl same)) ?_
  intro sign j pos z ready active collar window
  have next : j.val - 1 + 1 < m := by omega
  have below := fringe_below_next T (j := ⟨j.val - 1, by omega⟩) next (collar_subset_fringe T sign _ collar)
  have e : (⟨j.val - 1 + 1, next⟩ : Fin m) = j := Fin.ext (by simp; omega)
  rw [e] at below
  have atPoint := quiet z ready (Or.inr ⟨j, pos, active, window⟩)
  exact ⟨fun α w hw => atPoint.raw sign j α w hw below,
    fun α l asked w hw => atPoint.background sign j α l asked w hw below⟩

open Hilbert16.OwningSymbols in
/-- Quiet reads on the selected complex points give the solved safe
columns at every selected real time, with one common threshold. -/
theorem exists_safeColumns_of_marked_reads {D : PullRoom G} {Mark : Type} {path : G.Lift → Mark}
    {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool} {hC : clean = true → C.tree.array.IsPositive}
    {inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain}
    {marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)}
    {tag : G.Lift} {direction : Fin (n + k)} {lists : ItemDomainLists m n b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)}
    {c K : ℝ} (K0 : 0 < K) {Y Y' : Finset (Bool × PacketLabel m)} {t t' : Finset (OldItem m q)} {N N' : ℕ}
    (grow : LabelsGrow C.toPacketAtlas clean hC G c Y t N N')
    (grow' : ∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N')
    (labels : LabelsOf W Y Y') (words : ∀ w ∈ W.derivatives, w.length ≤ N)
    (rooms : A.InAngularRooms) {H : RateThreshold m} (common : CommonFar A H)
    (coverage : ∀ i (z : ℂ), (A.test i).InWindow H z.re → (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    (mark : ι → Bool → Fin m → G.Lift)
    (germs : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
      SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)
        sign j ((E i).lift sign j) (mark i sign j) ((A.test i).input z))
    (times : ι → Set ℝ)
    (quiet : ∀ i u, u ∈ times i → ∀ sign j z,
      z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow H z.re → ColumnPoint (A.test i) u sign j z →
      QuietReadAt C.toPacketAtlas clean (A.test i) (mark i) t N' c K sign j z ∧
        ∀ l, QuietReadAt (C.backgroundAtlas l) true (A.test i) (mark i) t' N' c K sign j z) :
    ∃ H' : RateThreshold m, CommonFar A H' ∧ ∀ i u, u ∈ times i → SafeColumn (E i) H' (growthConstant N' (2 * K)) u := by
  obtain ⟨L, large⟩ := exists_ownSize_large A rooms 1
  let H' : RateThreshold m := ⟨H.comparisons ++ (farThreshold m L).comparisons⟩
  have window (i : ι) {x : ℝ} (h : (A.test i).InWindow H' x) :
      (A.test i).InWindow H x ∧ Far (A.test i).path L x := by
    obtain ⟨ready, far⟩ := (RateThreshold.ready_append H (farThreshold m L)).mp h.2
    exact ⟨⟨h.1, ready⟩, farThreshold_ready far⟩
  have band (i : ι) (u : ℝ) (chosen : u ∈ times i) (sign : Bool) (j : Fin m) (z : ℂ)
      (below : z ∈ ((A.test i).geometry.room sign j).belowSide) (ready : (A.test i).InWindow H' z.re)
      (at' : ColumnPoint (A.test i) u sign j z) : ColumnGrowthAtBand (E i) (growthConstant N' (2 * K)) sign j z := by
    obtain ⟨start, far⟩ := window i ready
    obtain ⟨main, back⟩ := quiet i u chosen sign j z below start at'
    exact column_growth_at_band_of_marked_reads grow grow' labels words K0 below (large i sign j z below.1 far).1
      (mark i) (germs i sign j z below start.2) main back
  refine ⟨H', common.append (farThreshold_common A L), fun i u chosen =>
    safeColumn_of_band_growth (fun z ready => coverage i z (window i ready).1) (fun z ready same => ?_) ?_⟩
  · exact ⟨fun sign j α w hw below => (band i u chosen sign j z below ready (Or.inl same)).raw α w hw,
      fun sign j α l asked w hw below => (band i u chosen sign j z below ready (Or.inl same)).background α l asked w hw⟩
  · intro sign j pos z ready active collar short
    have next : j.val - 1 + 1 < m := by omega
    have below := fringe_below_next (A.test i) (j := ⟨j.val - 1, by omega⟩) next (collar_subset_fringe (A.test i) sign _ collar)
    have index : (⟨j.val - 1 + 1, next⟩ : Fin m) = j := Fin.ext (by simp; omega)
    rw [index] at below
    exact band i u chosen sign j z below ready (Or.inr ⟨pos, active, collar, short⟩)

#print axioms label_growth_of_reads
#print axioms label_growth_of_reads_at
#print axioms growthConstant_mono
#print axioms bandSize_le_exp
#print axioms column_growth_at_band_of_reads
#print axioms column_growth_at_band_of_marked_reads
#print axioms column_growth_of_reads
#print axioms safeColumn_of_band_growth
#print axioms safeColumn_of_growth
#print axioms exists_safeColumns_of_marked_reads

end Hilbert16.CleanRoom.Series
