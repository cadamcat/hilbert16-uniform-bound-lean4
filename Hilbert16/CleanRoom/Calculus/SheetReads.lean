import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.RequestRooms.AngularRooms
/-! # Derivatives and seams of the sheets at the targets of a family

At every far target of a tuned family the sheets over the input of a test near the Taylor centre of the branch have
bounded derivatives, small derivatives in the free directions, and on the own collar small seams against the sheet
of the next band or the limiting root.
Source: `04-calculus.tex:825–869,889–961,971–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagContours
open Hilbert16.ExponentialMonomial
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The states near the Taylor centre of the branch at the far targets of a tuned family through real points of `V`
lie near the germ, after the order `jets` of the family. Source: `04-calculus.tex:46–57,825–855`. -/
def BranchPositionIn {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem) (J : ℕ) (r : ℝ) (V : Set (Space n)) (jets : ℕ) :
    Prop :=
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) → ∀ E : ℝ, 0 ≤ E →
          ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
            far.Ready (A.test i).path z.re → (A.test i).ordinary.real_reference z.re ∈ V →
            packetRealSourcePath (A.test i) z.re ∈ room.problem.sourceDomain →
            ∀ x : ComplexSpace q, ‖x - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
              (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput ((A.test i).input z) x) ∈
                ball (Blueprint.complexify (Fin.append b u)) r

/-- The states near the Taylor centre of the branch at the far targets of a tuned family lie near the germ.
Source: `04-calculus.tex:46–57,825–855`. -/
theorem exists_branchPosition_at {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem) (J : ℕ)
    {r : ℝ} (r0 : 0 < r) {V₂ : Set (Space n)} {jets₂ : ℕ}
    (branch : X.square.BranchTestJetsIn room B (J + 2) V₂ jets₂ (r / 4)) :
    ∃ jets : ℕ, BranchPositionIn X room B J r (V₂ ∩ ball b (r / 4)) jets := by
  let ρ := r / 4
  have ρ0 : 0 < ρ := by positivity
  refine ⟨max jets₂ (J + 2), ?_⟩
  intro R ι A jet taylor tuned E E0
  obtain ⟨K, farB, K0, commonB, estimate⟩ := branch A ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) tuned
  obtain ⟨D₀, drift⟩ := A.ordinary_room_drift
  let c₀ := A.commonBound
  have c₀0 : 0 < c₀ := A.commonBound_positive
  let C : ℝ := K * (c₀ + 1) + 1
  have C0 : 0 < C := by positivity
  let s₀ : ℝ := min 1 (r / (4 * (E + C * (J + 2) + |D₀| + 1)))
  have denominator : 0 < 4 * (E + C * (J + 2) + |D₀| + 1) := by positivity
  have s₀0 : 0 < s₀ := lt_min one_pos (by positivity)
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U₀, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds s₀0))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U₀
  refine ⟨⟨farB.comparisons ++ farU.comparisons⟩, commonB.append commonU, fun i sign j z hz ready near source x hx => ?_⟩
  let T := A.test i
  let t := z.re
  have cut : T.workingAnchor - R.backstep < t := T.cut_lt_re_of_mem_room hz
  have readyB : farB.Ready T.path t := fun x hx => ready x (List.mem_append_left _ hx)
  have readyU : farU.Ready T.path t := fun x hx => ready x (List.mem_append_right _ hx)
  have small : |z.im| ≤ s₀ := (roomHeight_le A hz).trans (low t (late i t cut readyU))
  have unit : |z.im| ≤ 1 := small.trans (min_le_left _ _)
  obtain ⟨close, derivative⟩ := estimate i t cut readyB near.1 source
  have jets (a : ℕ) (pos : 0 < a) (ha : a ≤ J + 2) (l : Fin q) :
      ‖realJet a (fun s => (B.value (packetRealSourcePath T s) l : ℂ)) t‖ ≤ C := by
    have h := derivative c₀ c₀0.le (fun l a _ ha => A.ordinary_jet_bound i l a
      (ha.trans ((le_max_right _ _).trans jet)) t (PacketTest.real_mem_domain T cut) cut.le) a pos ha l
    have clock : Real.exp (-Real.exp t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
    refine h.trans ?_
    dsimp only [C]
    have : K * (c₀ + Real.exp (-Real.exp t)) ≤ K * (c₀ + 1) := by gcongr
    linarith
  have tiny : (E + C * (J + 2) + |D₀| + 1) * |z.im| ≤ r / 4 := by
    have h := small.trans (min_le_right _ _)
    rw [le_div_iff₀ denominator] at h
    linarith
  have split : E * |z.im| + C * (J + 2) * |z.im| + |D₀| * |z.im| + |z.im| ≤ r / 4 := by
    calc _ = (E + C * (J + 2) + |D₀| + 1) * |z.im| := by ring
      _ ≤ _ := tiny
  have p₁ : 0 ≤ E * |z.im| := by positivity
  have p₂ : 0 ≤ C * (J + 2) * |z.im| := by positivity
  have p₃ : 0 ≤ |D₀| * |z.im| := by positivity
  have p₄ : 0 ≤ |z.im| := abs_nonneg _
  let centre := branchTaylor B.value T (J + 2) z
  refine mem_ball_iff_norm.mpr ((pi_norm_lt_iff r0).mpr fun l => ?_)
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · have form : ((ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput (T.input z) x) -
        Blueprint.complexify (Fin.append b u)) (Fin.castAdd q l) = T.ordinary.value z l - (b l : ℂ) := by
      change ordinaryGraphInput (T.input z) x (Fin.castAdd k (Fin.castAdd q l)) - ((Fin.append b u (Fin.castAdd q l) : ℝ) : ℂ) = _
      simp only [ordinaryGraphInput, PacketTest.input, Fin.append_left]
    rw [form]
    have h₁ := (norm_le_pi_norm _ l).trans (drift i sign j z hz cut.le unit)
    have h₂ := (norm_le_pi_norm _ l).trans_lt (mem_ball_iff_norm.mp near.2)
    simp only [Pi.sub_apply] at h₁ h₂
    have h₃ : ‖((T.ordinary.real_reference z.re l : ℝ) : ℂ) - (b l : ℂ)‖ < r / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact h₂
    have h₄ := norm_add_le (T.ordinary.value z l - (T.ordinary.real_reference z.re l : ℂ))
      ((T.ordinary.real_reference z.re l : ℂ) - (b l : ℂ))
    rw [sub_add_sub_cancel] at h₄
    have h₅ : D₀ * |z.im| ≤ |D₀| * |z.im| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    linarith
  · have form : ((ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput (T.input z) x) -
        Blueprint.complexify (Fin.append b u)) (Fin.natAdd n l) = x l - (u l : ℂ) := by
      change ordinaryGraphInput (T.input z) x (Fin.castAdd k (Fin.natAdd n l)) - ((Fin.append b u (Fin.natAdd n l) : ℝ) : ℂ) = _
      simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
    rw [form]
    have h₁ := (norm_le_pi_norm (x - centre) l).trans hx
    have h₂ := branchTaylor_gap B.value T z C (lo := 1) (hi := J + 3) one_pos (by omega) unit C0.le
      (fun a ha l => jets a (Finset.mem_Ico.mp ha).1 (by have := (Finset.mem_Ico.mp ha).2; omega) l)
    have h₂ := (norm_le_pi_norm _ l).trans h₂
    have base : branchTaylor B.value T (1 - 1) z l = (B.value (packetRealSourcePath T t) l : ℂ) := by
      change realTaylor 0 _ z.re z.im = _
      simp [realTaylor, realJet, packetRealSourcePath, t]
    simp only [Pi.sub_apply, show J + 3 - 1 = J + 2 from rfl, pow_one] at h₁ h₂
    rw [base] at h₂
    have h₃ := (norm_le_pi_norm _ l).trans_lt close
    simp only [Pi.sub_apply] at h₃
    have h₄ : ‖(B.value (packetRealSourcePath T t) l : ℂ) - (u l : ℂ)‖ < r / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact h₃
    have power : |z.im| ^ (J + 3) ≤ |z.im| := pow_le_of_le_one (abs_nonneg _) unit (by omega)
    have h₅ : E * |z.im| ^ (J + 3) ≤ E * |z.im| := mul_le_mul_of_nonneg_left power E0
    have h₆ : C * ((J + 2 : ℕ) : ℝ) * |z.im| = C * (J + 2) * |z.im| := by
      push_cast
      ring
    rw [h₆] at h₂
    have h₇ := norm_add_le (x l - centre l) (centre l - (B.value (packetRealSourcePath T t) l : ℂ))
    rw [sub_add_sub_cancel] at h₇
    have h₈ := norm_add_le (x l - (B.value (packetRealSourcePath T t) l : ℂ))
      ((B.value (packetRealSourcePath T t) l : ℂ) - (u l : ℂ))
    rw [sub_add_sub_cancel] at h₈
    have h₉ : ‖centre l - (B.value (packetRealSourcePath T t) l : ℂ)‖ ≤ C * (J + 2) * |z.im| := h₂
    linarith


/-- The states near the Taylor centre of the branch lie near the germ, for one order. -/
theorem exists_branchPosition {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem) (J : ℕ)
    {r : ℝ} (r0 : 0 < r) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧ BranchPositionIn X room B J r V jets := by
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨V₂, jets₂, openV₂, inV₂, branch⟩ := X.square.branchTestJets X.reads anchors X.level_nonneg region room B
    (J + 2) (by positivity : (0 : ℝ) < r / 4)
  obtain ⟨jets, h⟩ := exists_branchPosition_at X anchors room B J r0 branch
  exact ⟨V₂ ∩ ball b (r / 4), jets, openV₂.inter isOpen_ball, ⟨inV₂, mem_ball_self (by positivity)⟩, h⟩

/-- Over a square read in one room for every order, the states near the Taylor centre of the branch lie near the germ
in one neighbourhood for every order. Source: `04-calculus.tex:46–57,825–855`. -/
theorem exists_roomBranchPosition {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {r : ℝ} (r0 : 0 < r) :
    ∀ T : ℕ, ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ J : ℕ, J + 2 ≤ T → ∃ jets : ℕ,
      BranchPositionIn X room B J r V jets := by
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  intro T
  obtain ⟨V₂, openV₂, inV₂, every⟩ := X.square.roomBranchTestJets oneRoom anchors X.level_nonneg region room B
    (by positivity : (0 : ℝ) < r / 4) T
  refine ⟨V₂ ∩ ball b (r / 4), openV₂.inter isOpen_ball, ⟨inV₂, mem_ball_self (by positivity)⟩, fun J fits => ?_⟩
  obtain ⟨jets₂, branch⟩ := every (J + 2) fits
  exact exists_branchPosition_at X anchors room B J r0 branch
/-- The derivatives of one sheet through a finite order. Source: `04-calculus.tex:948–961`. -/
structure SheetBounds {sign : Bool} {j : Fin m} {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign j y) (N : ℕ)
    (C weight ε : ℝ) (logs : Fin k → ℝ) : Prop where
  jets : ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N → ‖complexVectorJet word sheet.graph y‖ ≤ C
  free : ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N → ∀ l : Fin k,
    (∃ slot ∈ word, slot ∈ freeSlots n k l) → j ≤ F.freeNode l →
      Real.exp (weight * logs l) * ‖complexVectorJet word sheet.graph y‖ ≤ ε
  early : ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N → ∀ l : Fin k,
    (∃ slot ∈ word, slot ∈ freeSlots n k l) → F.freeNode l < j → complexVectorJet word sheet.graph y = 0

theorem SquareRead.mono {sign : Bool} {j : Fin m} {tag : Tag} {N N' : ℕ} {M M' weight ε : ℝ} {logs : Fin k → ℝ}
    {Y : ComplexSpace ((n + q) + k)} (h : SquareRead P sign j tag N M weight ε logs Y) (leN : N' ≤ N) (leM : M ≤ M') :
    SquareRead P sign j tag N' M' weight ε logs Y where
  represented := h.represented
  smooth := h.smooth
  jets word short := (h.jets word (short.trans leN)).trans leM
  free word short := h.free word (short.trans leN)
  early word short := h.early word (short.trans leN)
  margin := h.margin

/-- The own fringe of a band lies in the usable part of the next band. Source: `02-flags.tex:581–634`. -/
theorem usablePacketBand_next {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (usable : z ∈ usablePacketBand T sign j)
    (high : (T.geometry.room sign j).good z.re - (T.geometry.room sign j).collarWidth z.re < signedHeight sign z)
    (h : j.val + 1 < m) : z ∈ usablePacketBand T sign ⟨j.val + 1, h⟩ := by
  refine ⟨T.geometry.fringe_overlap sign j h ⟨usable.1, high, usable.2⟩, ?_⟩
  have started : T.geometry.commonStart < z.re := by rw [← T.geometry.common_start sign j]; exact usable.1.1
  have started' (l : Fin m) : (T.geometry.room sign l).start < z.re := by rw [T.geometry.common_start]; exact started
  have nested := T.geometry.contours_nested sign j h z.re started
  have width := (T.geometry.room sign j).side_positive z.re (started' j)
  have collar := (T.geometry.room sign ⟨j.val + 1, h⟩).collar_positive z.re (started' _)
  have width' := (T.geometry.room sign ⟨j.val + 1, h⟩).side_positive z.re (started' _)
  have order := (T.geometry.room sign ⟨j.val + 1, h⟩).ordered z.re (started' _)
  have := usable.2
  linarith [order.2.1]

/-- Square reads within one radius of the germ and one tolerance, for every order.
Source: `04-calculus.tex:825–869,889–939`. -/
def CoreSquare.SquareReadsWithin (S : CoreSquare P) (r η : ℝ) : Prop :=
  ∀ {N : ℕ}, 1 ≤ N → ∀ {Q : PacketRequest m (n + q) k (Fin.append b u)},
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ Q.derivatives) →
      ∀ {M weight ε : ℝ} {logs : Fin k → ℝ} {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace ((n + q) + k)},
        0 ≤ M → 0 ≤ weight → 0 ≤ ε → ε ≤ η → (∀ l, 0 ≤ logs l) → (∀ l l', F.freeNode l ≤ F.freeNode l' → logs l' ≤ logs l) →
        (ordinaryProjectionCLM (n + q) k) Y ∈ ball (complexify (Fin.append b u)) r →
        (∀ c, ∃ ρ : RepresentativeAt ((S.core c).raw sign ⟨j.castSucc, 0⟩) tag Y,
          BandRead (S.core c) Q M weight ε logs ρ) →
        SquareRead P sign j tag N (max M ε) weight ε logs Y

variable (P) in
/-- Seams of the sheets against the limiting root within one radius of the germ, for every order.
Source: `04-calculus.tex:971–996`. -/
def LimitSeamsWithin (ρ : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∀ {sign : Bool} {j : Fin m} {y : ComplexSpace (n + k)} (sheet : TestedSheet P sign j y)
      {weight ε : ℝ} {logs : Fin k → ℝ} (v : ComplexSpace (n + k) → ComplexSpace q),
      SquareRead P sign j sheet.lift N M weight ε logs (ordinaryGraphInput y (sheet.graph y)) →
      ContDiffAt ℝ (⊤ : ℕ∞) v y → (∀ᶠ w in 𝓝 y, limitField P (ordinaryGraphInput w (v w)) = 0) →
      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (sheet.graph y)) ∈ ball (complexify (Fin.append b u)) ρ →
      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (v y)) ∈ ball (complexify (Fin.append b u)) ρ →
      ∀ error : ℝ, 0 ≤ error →
      (∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N →
        ‖complexVectorJet word (bandField P sign j sheet.lift) (ordinaryGraphInput y (sheet.graph y)) -
          complexVectorJet word (limitField P) (ordinaryGraphInput y (sheet.graph y))‖ ≤ error) →
      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
        ‖complexVectorJet word sheet.graph y - complexVectorJet word v y‖ ≤ C * error

/-- The derivatives and seams of the sheets near the branch at all far targets of a tuned family over real points of `V`,
after the side weight, the join ceilings, the orders and the backstep of the family.
Source: `04-calculus.tex:825–869,889–961,971–996`. -/
def SheetReadsIn {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ) (J N : ℕ)
    (β ρ : ℝ) (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) → jets ≤ R.jetOrder →
        jets ≤ R.taylorOrder → R.backstep ≤ β → A.InAngularRooms → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) → SlowForward A →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → ∀ E : ℝ, 0 ≤ E →
          ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m,
            CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
              BranchColumn W.chart room B V (A.test i) z.re →
              ∀ sheet : TestedSheet P sign j ((A.test i).input z), sheet.lift = mark (A.test i).path.freeLog sign j →
                ‖sheet.graph ((A.test i).input z) - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                SheetBounds sheet N C weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) ∧
                (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                    signedHeight sign z →
                  ∀ f : RepresentativeAt (W.chart.logarithm sign j j) (mark (A.test i).path.freeLog sign j)
                      (ordinaryGraphInput ((A.test i).input z) (sheet.graph ((A.test i).input z))),
                    (∀ h : j.val + 1 < m, ∀ sheet' : TestedSheet P sign ⟨j.val + 1, h⟩ ((A.test i).input z),
                      sheet'.lift = mark (A.test i).path.freeLog sign ⟨j.val + 1, h⟩ →
                      ‖sheet'.graph ((A.test i).input z) - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
                        ‖complexVectorJet word sheet.graph ((A.test i).input z) -
                          complexVectorJet word sheet'.graph ((A.test i).input z)‖ ≤
                            min (C * Real.exp (-p * (Complex.exp f.value).re))
                              (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))) ∧
                    (j.val + 1 = m → ∀ v : ComplexSpace (n + k) → ComplexSpace q,
                      ContDiffAt ℝ (⊤ : ℕ∞) v ((A.test i).input z) →
                      (∀ᶠ w in 𝓝 ((A.test i).input z), limitField P (ordinaryGraphInput w (v w)) = 0) →
                      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput ((A.test i).input z) (v ((A.test i).input z))) ∈
                        ball (Blueprint.complexify (Fin.append b u)) ρ →
                      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
                        ‖complexVectorJet word sheet.graph ((A.test i).input z) -
                          complexVectorJet word v ((A.test i).input z)‖ ≤ C * Real.exp (-p * (Complex.exp f.value).re)) ∧
                    (Fin q → 0 ≤ (Complex.exp f.value).re))

/-- Sheet derivatives and seams on one chosen reading family. -/
def SheetReadsForFamily {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (J N : ℕ)
    (ρ : ℝ) (V : Set (Space n)) (lead : ℝ)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) : Prop :=
  ∀ E : ℝ, 0 ≤ E →
          ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m,
            CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
              BranchColumn W.chart room B V (A.test i) z.re →
              ∀ sheet : TestedSheet P sign j ((A.test i).input z), sheet.lift = mark (A.test i).path.freeLog sign j →
                ‖sheet.graph ((A.test i).input z) - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                SheetBounds sheet N C weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) ∧
                (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                    signedHeight sign z →
                  ∀ f : RepresentativeAt (W.chart.logarithm sign j j) (mark (A.test i).path.freeLog sign j)
                      (ordinaryGraphInput ((A.test i).input z) (sheet.graph ((A.test i).input z))),
                    (∀ h : j.val + 1 < m, ∀ sheet' : TestedSheet P sign ⟨j.val + 1, h⟩ ((A.test i).input z),
                      sheet'.lift = mark (A.test i).path.freeLog sign ⟨j.val + 1, h⟩ →
                      ‖sheet'.graph ((A.test i).input z) - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
                        ‖complexVectorJet word sheet.graph ((A.test i).input z) -
                          complexVectorJet word sheet'.graph ((A.test i).input z)‖ ≤
                            min (C * Real.exp (-p * (Complex.exp f.value).re))
                              (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))) ∧
                    (j.val + 1 = m → ∀ v : ComplexSpace (n + k) → ComplexSpace q,
                      ContDiffAt ℝ (⊤ : ℕ∞) v ((A.test i).input z) →
                      (∀ᶠ w in 𝓝 ((A.test i).input z), limitField P (ordinaryGraphInput w (v w)) = 0) →
                      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput ((A.test i).input z) (v ((A.test i).input z))) ∈
                        ball (Blueprint.complexify (Fin.append b u)) ρ →
                      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
                        ‖complexVectorJet word sheet.graph ((A.test i).input z) -
                          complexVectorJet word v ((A.test i).input z)‖ ≤ C * Real.exp (-p * (Complex.exp f.value).re)) ∧
                    (Fin q → 0 ≤ (Complex.exp f.value).re))

/-- The derivative and seam estimates use the equation reads on the selected
family and the position of its Taylor tubes. Source: `04-calculus.tex:889–996`. -/
theorem exists_sheetReadsForFamily {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J N : ℕ} (N1 : 1 ≤ N)
    {r η : ℝ} (r0 : 0 < r) (η0 : 0 < η) (squares : (CoreSquare.ofSystem S).SquareReadsWithin r η)
    {ρ : ℝ} (seams : LimitSeamsWithin P ρ) {V₁ V₂ : Set (Space n)} {jets₂ : ℕ} {lead : ℝ}
    {Q : PacketRequest m (n + q) k (Fin.append b u)}
    (words : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N + 1 → word ∈ Q.derivatives)
    (position : BranchPositionIn X room B J (min r ρ) V₂ jets₂)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (jet : jets₂ ≤ R.jetOrder) (taylor : jets₂ ≤ R.taylorOrder) (tuned : ∀ i, TunedFreeRules (A.test i).path)
    (reads : BranchPointReads X room B mark Q J 0 4 3 V₁ lead A) :
    SheetReadsForFamily X room B mark J N ρ (V₁ ∩ V₂) lead A := by
  classical
  let square := CoreSquare.ofSystem S
  have squareRead := @squares (N + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have limits := seams N N1
  intro E E0
  obtain ⟨M₀, p, M₀0, p0, final⟩ := reads E E0
  obtain ⟨farP, commonP, placed⟩ := position A jet taylor tuned E E0
  obtain ⟨farL, commonL, floors⟩ := controlledFamily_lateFloors A 1 one_pos
  let M := max M₀ η
  have M0 : 0 ≤ M := M₀0.le.trans (le_max_left _ _)
  obtain ⟨C₁, C₁0, sheets⟩ := exists_sheetJets P N1 M0
  obtain ⟨C₂, C₂0, seams⟩ := exists_sheetSeam P N1 M0
  obtain ⟨C₃, C₃0, limit⟩ := limits M M0
  let size : ℝ := ‖Blueprint.complexify (Fin.append b u)‖ + r
  have size0 : 0 ≤ size := by positivity
  refine ⟨C₁ + size + C₂ * M₀ + C₃ * M₀, p, by positivity, p0, fun weight ε ε0 => ?_⟩
  let ε' := min η (ε / (C₁ + C₂))
  have ε'0 : 0 < ε' := lt_min η0 (by positivity)
  let w := max weight 0
  obtain ⟨farR, commonR, read⟩ := final w ε' ε'0
  refine ⟨⟨farP.comparisons ++ (farL.comparisons ++ farR.comparisons)⟩,
    commonP.append (commonL.append commonR), ?_⟩
  intro i sign j z hz upward ready farther column sheet lift close
  let T := A.test i
  let y := T.input z
  let t := z.re
  have cut : T.workingAnchor - R.backstep < t := T.cut_lt_re_of_mem_room hz.1
  have readyP : farP.Ready T.path t := fun x hx => ready x (List.mem_append_left _ hx)
  have readyL : farL.Ready T.path t := fun x hx => ready x (List.mem_append_right _ (List.mem_append_left _ hx))
  have readyR : farR.Ready T.path t := fun x hx => ready x (List.mem_append_right _ (List.mem_append_right _ hx))
  obtain ⟨_, nodes, gaps⟩ := floors i t (T.path_backstep.trans_lt cut) readyL
  have logs0 (l : Fin k) : 0 ≤ T.path.referenceLog (F.freeNode l) t := zero_le_one.trans (nodes _).1
  have logOrder (l l' : Fin k) (h : F.freeNode l ≤ F.freeNode l') :
      T.path.referenceLog (F.freeNode l') t ≤ T.path.referenceLog (F.freeNode l) t := by
    rcases h.eq_or_lt with eq | lt
    · rw [eq]
    · have h := gaps _ _ lt
      change 1 ≤ T.path.referenceLog (F.freeNode l) t - T.path.referenceLog (F.freeNode l') t at h
      linarith
  have column' : BranchColumn W.chart room B V₁ T z.re := ⟨column.near.1, column.source, column.frame⟩
  have place (x : ComplexSpace q) (hx : x ∈ closedBall (branchTaylor B.value T (J + 2) z) (E * |z.im| ^ (J + 3))) :=
    placed i sign j z hz.1 readyP column.near.2 column.source x (mem_closedBall_iff_norm.mp hx)
  -- the equations of a usable band are read on the ball of the Taylor centre
  have at_ {j' : Fin m} (hz' : z ∈ usablePacketBand T sign j') (x : ComplexSpace q)
      (hx : x ∈ closedBall (branchTaylor B.value T (J + 2) z) (E * |z.im| ^ (J + 3))) :
      SquareRead P sign j' (mark T.path.freeLog sign j') (N + 1) M w ε' (fun l => T.path.referenceLog (F.freeNode l) t)
        (ordinaryGraphInput y x) := by
    have h := (read i sign j' z hz' upward readyR farther column' x (mem_closedBall_iff_norm.mp hx)).2.1
    refine (squareRead words M₀0.le (le_max_right _ _) ε'0.le (min_le_left _ _) logs0 logOrder
      (ball_subset_ball (min_le_left _ _) (place x hx)) fun c => ?_).mono le_rfl (max_le_max le_rfl (min_le_left _ _))
    obtain ⟨σ, good, _⟩ := h c
    exact ⟨σ, good⟩
  have centred : sheet.graph y ∈ closedBall (branchTaylor B.value T (J + 2) z) (E * |z.im| ^ (J + 3)) :=
    mem_closedBall_iff_norm.mpr close
  have here := at_ hz _ centred
  rw [← lift] at here
  obtain ⟨plain, free, early⟩ := sheets sheet ε'0 (here.mono (Nat.le_succ N) le_rfl)
  have pays : C₁ * ε' ≤ ε := by
    calc _ ≤ (C₁ + C₂) * (ε / (C₁ + C₂)) :=
        mul_le_mul (le_add_of_nonneg_right C₂0.le) (min_le_right _ _) ε'0.le (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have pays₂ : C₂ * ε' ≤ ε := by
    calc _ ≤ (C₁ + C₂) * (ε / (C₁ + C₂)) :=
        mul_le_mul (le_add_of_nonneg_left C₁0.le) (min_le_right _ _) ε'0.le (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have value : ‖sheet.graph y‖ ≤ size := by
    have h := mem_ball_iff_norm.mp (ball_subset_ball (min_le_left _ _) (place _ centred))
    have h' := norm_add_le ((ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (sheet.graph y)) -
      Blueprint.complexify (Fin.append b u)) (Blueprint.complexify (Fin.append b u))
    rw [sub_add_cancel] at h'
    have total : ‖(ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (sheet.graph y))‖ ≤ size := by
      dsimp only [size]
      linarith
    refine (pi_norm_le_iff_of_nonneg size0).mpr fun c => ?_
    have h := (norm_le_pi_norm ((ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (sheet.graph y))) (Fin.natAdd n c)).trans total
    have e : (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y (sheet.graph y)) (Fin.natAdd n c) = sheet.graph y c := by
      change ordinaryGraphInput y (sheet.graph y) (Fin.castAdd k (Fin.natAdd n c)) = _
      simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
    rwa [e] at h
  have rest₂ : 0 ≤ C₂ * M₀ := by positivity
  have rest₃ : 0 ≤ C₃ * M₀ := by positivity
  refine ⟨⟨fun word short => ?_, fun word short l hit kept => ?_, early⟩, fun high f => ?_⟩
  · rcases Nat.eq_zero_or_pos word.length with empty | pos
    · obtain rfl := List.length_eq_zero_iff.mp empty
      change ‖sheet.graph y‖ ≤ _
      linarith
    · have := plain word pos short
      linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)) ((free word short l hit kept).trans pays)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (logs0 l)
  · -- the seams of the equations at the root
    have h := (read i sign j z hz upward readyR farther column' _ close).2.1
    choose σ _ collar using h
    have own (c : Fin q) := (collar c high).2 f
    have error0 : 0 ≤ M₀ * Real.exp (-p * (Complex.exp f.value).re) := by positivity
    have weak0 : 0 ≤ ε' * Real.exp (-w * T.path.referenceLog j t) := by positivity
    obtain ⟨next, last⟩ := square.fieldSeam (N := N) (Q := Q) (fun word short => words word (short.trans (Nat.le_succ N)))
      error0 (lift := mark T.path.freeLog) (sign := sign) (j := j) (Y := ordinaryGraphInput y (sheet.graph y))
      (fun c => ⟨σ c, (own c).2⟩)
    obtain ⟨weakNext, _⟩ := square.fieldSeam (N := N) (Q := Q) (fun word short => words word (short.trans (Nat.le_succ N)))
      weak0 (lift := mark T.path.freeLog) (sign := sign) (j := j) (Y := ordinaryGraphInput y (sheet.graph y))
      (fun c => ⟨σ c, (collar c high).1⟩)
    refine ⟨fun h sheet' lift' close' word short => ?_, fun terminal v smooth zero near' word short => ?_,
      fun l => (own l).1⟩
    · have usable' := usablePacketBand_next T hz high h
      have compare := seams sheet sheet' (centre := branchTaylor B.value T (J + 2) z) (ρ := E * |z.im| ^ (J + 3))
        (here.mono (Nat.le_succ N) le_rfl) (fun x hx => by rw [lift']; exact at_ usable' x hx) centred
        (mem_closedBall_iff_norm.mpr close')
      refine le_min ?_ ?_
      · refine (compare _ error0 (fun word short => by rw [lift, lift']; exact next h word short) word short).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        linarith
      · refine (compare _ weak0 (fun word short => by rw [lift, lift']; exact weakNext h word short) word short).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul pays₂ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) ε0.le
        exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (zero_le_one.trans (nodes j).1)
    · have bound := limit sheet v (here.mono (Nat.le_succ N) le_rfl) smooth zero
        (ball_subset_ball (min_le_right _ _) (place _ centred)) near' _ error0
        (fun word short => by rw [lift]; exact last terminal word short) word short
      refine bound.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      linarith

/-- The derivatives and seams of the sheets from the reads of the equations at one word request, square reads and
limiting seams within radii, and the positions of the states near the Taylor centre.
Source: `04-calculus.tex:825–869,889–961,971–996`. -/
theorem exists_sheetReads_at {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {J N : ℕ} (N1 : 1 ≤ N) (β : ℝ)
    (held : Finset (Fin m)) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) {r η : ℝ} (r0 : 0 < r) (η0 : 0 < η)
    (squares : (CoreSquare.ofSystem S).SquareReadsWithin r η) {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ)
    {V₁ : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets₁ : ℕ} {lead : ℝ}
    (join0 : ∀ j, 0 < join j ∧ (j ∈ held → 16 * ceiling j ≤ 16 * join j))
    (reads : BranchReadsIn X room B mark power
      (wordRequest m k (Fin.append b u) (N + 1) β held fun j => mul_pos (by norm_num : (0 : ℝ) < 16) (ceiling0 j)) J 0 4 3
      V₁ side join jets₁ lead)
    {V₂ : Set (Space n)} {jets₂ : ℕ} (position : BranchPositionIn X room B J (min r ρ) V₂ jets₂) :
    SheetReadsIn X room B mark power J N β ρ (V₁ ∩ V₂) side join (max jets₁ jets₂) lead := by
  intro R ι A weight joins jet taylor back angular tuned explicit slowA floor control inner less powers
  exact exists_sheetReadsForFamily X room B N1 r0 η0 squares seams (fun _ short => mem_wordRequest short) position
    A ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor) tuned
    (reads A weight joins ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
      (back.trans_lt ((lt_add_one β).trans_le (le_max_right _ _))) angular tuned explicit slowA floor control inner less powers)

/-- The sheets near the branch at all far targets of a tuned family: their derivatives, and their seams on the own
collars, with one lead for every backstep and every join ceilings below a cap.
Source: `03-separation.tex:191–204`; `04-calculus.tex:825–869,889–961,971–996`. -/
theorem exists_sheetReads {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    {power : ℝ} (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart power mark) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem)
    {order : ℕ} (serve : ServesFrame W.chart mark order power) {J : ℕ} (orders : order ≤ J)
    {N : ℕ} (N1 : 1 ≤ N) (sharp : 7 ≤ order) (held : Finset (Fin m)) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ) {ceiling : Fin m → ℝ}
    (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) →
    ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (ρ : ℝ), IsOpen V ∧ b ∈ V ∧
      (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧ 0 < ρ ∧
      SheetReadsIn X room B mark power J N β ρ V side join jets lead := by
  classical
  obtain ⟨r, η, r0, η0, squares⟩ := (CoreSquare.ofSystem S).squareRead_uniform
  obtain ⟨ρ, ρ0, seams⟩ := exists_limitSeam_uniform P
  obtain ⟨cap, cap0, readsAll⟩ := exists_branchReads X leads anchors room B serve orders
    (wordRequest m k (Fin.append b u) 0 0 held fun _ => (one_pos : (0 : ℝ) < 1))
    (fun U hU => absurd hU (List.not_mem_nil)) (branchWordOrderBound m k (Fin.append b u) (N + 1)) sharp (weight₀ := 0)
    (power₀ := 4) (outer := 3) le_rfl (by norm_num) le_rfl (by norm_num)
  -- one lead for the class of the word requests through the order
  obtain ⟨lead, lead0, readsQ⟩ := readsAll
    (wordRequest m k (Fin.append b u) (N + 1) 0 held fun _ => (one_pos : (0 : ℝ) < 1))
    (wordRequest_keeps (Nat.zero_le (N + 1)) _ _) (wordRequest_ordersBelow _)
  refine ⟨fun j => cap j / 4, fun j => div_pos (cap0 j) four_pos, lead, lead0, fun β ceiling ceiling0 capped => ?_⟩
  obtain ⟨V₁, side, join, jets₁, openV₁, inV₁, join0, reads⟩ := readsQ _
    (wordRequest_sameBeforeCeiling 0 β held _ fun j => mul_pos (by norm_num : (0 : ℝ) < 16) (ceiling0 j))
    (fun j => by have h : 4 * ceiling j ≤ cap j / 4 := capped j; show 16 * ceiling j ≤ cap j; linarith)
    (wordRequest_gaps _)
  obtain ⟨V₂, jets₂, openV₂, inV₂, position⟩ := exists_branchPosition X anchors room B J (lt_min r0 ρ0)
  exact ⟨V₁ ∩ V₂, side, join, _, ρ, openV₁.inter openV₂, ⟨inV₁, inV₂⟩,
    fun j => ⟨(join0 j).1, fun h => le_of_mul_le_mul_left ((join0 j).2 h) (by norm_num : (0 : ℝ) < 16)⟩, ρ0,
    (exists_sheetReads_at X anchors room B N1 β held ceiling0 r0 η0 squares ρ0 seams join0 reads position)⟩

/-- Over a square read in one room up to each order and a chart which serves every request in one neighbourhood with
the starts of the trials and one lead per class, with angular laws of one room, the sheets near the branch have their
derivatives and seams within one radius, below one cap of the join ceilings fixed before the orders and a floor of the
ceilings of the service, and for each bound of the orders in one neighbourhood for every order up to the bound, with
one lead for every backstep.
Source: `03-separation.tex:191–204`; `04-calculus.tex:825–869,889–961,971–996`. -/
theorem exists_roomSheetReads {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near₀ : Set (ComplexSpace (n + q))}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed W.chart mark order power near₀))
    (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀)
    (leads : ∀ c, RoomReadLeads (S.tuple.core c) W.chart power mark) {J : ℕ} (orders : order ≤ J) (sharp : 7 ≤ order)
    (held : Finset (Fin m)) {floor : Fin m → ℝ} (floor0 : ∀ j, 0 < floor j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed W.chart mark order power near₀ jets Wf) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
    ∀ T : ℕ, ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ {N : ℕ}, 1 ≤ N → N + 1 ≤ T →
      ∃ jets : ℕ, ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ) {ceiling : Fin m → ℝ}
      (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) → ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
      SheetReadsIn X room B mark power J N β ρ V side join jets lead := by
  classical
  obtain ⟨r, η, r0, η0, squares⟩ := (CoreSquare.ofSystem S).squareRead_uniform
  obtain ⟨ρ, ρ0, seams⟩ := exists_limitSeam_uniform P
  let Q₀ := wordRequest m k (Fin.append b u) 0 0 held fun _ => (one_pos : (0 : ℝ) < 1)
  obtain ⟨V₂, openV₂, inV₂, positions⟩ := exists_roomBranchPosition X oneRoom anchors room B (lt_min r0 ρ0) (J + 2)
  obtain ⟨jets₂, position⟩ := positions J le_rfl
  obtain ⟨cap, cap0, readsAllT⟩ := exists_roomBranchReads X oneRoom anchors room B serves opened₀ inside₀ leads Q₀
    (fun U hU => absurd hU (List.not_mem_nil)) sharp (weight₀ := 0) (power₀ := 4) (outer := 3) le_rfl (by norm_num)
    le_rfl (by norm_num) floor0 floorServes
  refine ⟨ρ, ρ0, fun j => cap j / 4, fun j => div_pos (cap0 j) four_pos, fun T => ?_⟩
  let bound := branchWordOrderBound m k (Fin.append b u) (max T (J + 2))
  have topBound : max T (J + 2) ≤ bound := le_max_left _ _
  obtain ⟨V₁, openV₁, inV₁, readsAll⟩ := readsAllT bound
  refine ⟨V₁ ∩ V₂, openV₁.inter openV₂, ⟨inV₁, inV₂⟩, fun {N} N1 belowN => ?_⟩
  obtain ⟨jets₁, readsT⟩ := readsAll J orders ((le_max_right T (J + 2)).trans topBound)
  have within : branchWordOrderBound m k (Fin.append b u) (N + 1) ≤ bound := max_le_max (belowN.trans (le_max_left _ _)) le_rfl
  have words := wordRequest_ordersBelow (m := m) (k := k) (c := Fin.append b u) (N := N + 1) (β := 0) (held := held)
    fun _ => (one_pos : (0 : ℝ) < 1)
  -- one lead for the class of the word requests through the order
  obtain ⟨lead, lead0, readsQ⟩ := readsT
    (wordRequest m k (Fin.append b u) (N + 1) 0 held fun _ => (one_pos : (0 : ℝ) < 1))
    (wordRequest_keeps (Nat.zero_le _) _ _)
    ⟨words.1.trans within, words.2.1.trans within, fun w hw => (words.2.2 w hw).trans within⟩
  refine ⟨max jets₁ jets₂, lead, lead0, fun β ceiling ceiling0 capped => ?_⟩
  obtain ⟨side, join, join0, reads⟩ := readsQ _
    (wordRequest_sameBeforeCeiling 0 β held _ fun j => mul_pos (by norm_num : (0 : ℝ) < 16) (ceiling0 j))
    (fun j => by have h : 4 * ceiling j ≤ cap j / 4 := capped j; show 16 * ceiling j ≤ cap j; linarith)
    (wordRequest_gaps _)
  exact ⟨side, join,
    fun j => ⟨(join0 j).1, fun h => le_of_mul_le_mul_left ((join0 j).2 h) (by norm_num : (0 : ℝ) < 16)⟩,
    (exists_sheetReads_at X anchors room B N1 β held ceiling0 r0 η0 squares ρ0 seams join0 reads position)⟩
#print axioms exists_branchPosition_at
#print axioms exists_branchPosition
#print axioms exists_roomBranchPosition
#print axioms exists_sheetReadsForFamily
#print axioms exists_sheetReads_at
#print axioms exists_sheetReads
#print axioms exists_roomSheetReads

end Hilbert16.CleanRoom
