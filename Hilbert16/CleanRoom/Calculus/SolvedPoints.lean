import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledGrowthExponents
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetCoverage
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.Retest.PrefixSupport
/-! # The estimates of a solved member on the bands

On one controlled family let the sheets of the graph over all points at or below the sides be read, at finitely many old labels
which are known from the labels of the request. Then the solved member is evaluated at the determinations of the family at all
requested occurrences. Its raw functions, those of its backgrounds and the backgrounds themselves have the sizes and the defects
which the differentiated bounds ask.
Source: `03-separation.tex:78–112,149–205`; `04-calculus.tex:46–77,90–158,905–1004,1018–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (sigmoidEvaluation)
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-! ### Sheets on the bands -/

/-- The sheets of the graph over all points at or below the sides of a family are read at some old labels.
Source: `04-calculus.tex:46–77,95–127,905–977`. -/
def BandsRead (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool) {W : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b W ι) (mark : ι → Bool → Fin m → G.Lift) (t : Finset (OldItem m q)) (N : ℕ) (H : RateThreshold m)
    (c C : ℝ) (size mass : ι → Bool → Fin m → ℂ → ℝ) : Prop :=
  ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).belowSide → H.Ready (T.test i).path z.re →
    SheetRead (contextSymbols S) A clean t N c C (size i sign j z) (mass i sign j z) sign j.castSucc (mark i sign j) ((T.test i).input z)

/-- The size of the derivatives and the mass of the defects on the bands of a family, at one constant and one precision. -/
def bandSize {W : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b W ι) (K : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : ℝ :=
  Real.exp (K * ownSize (T.test i) sign j z + K)

def bandMass {W : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b W ι) (K p : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : ℝ :=
  K * defectSize ((T.test i).geometry.determination sign j) j p z

/-- Two finite families of finite sets have a common finite bound. -/
theorem exists_common_finset {α β : Type*} (Y : Finset α) (f g : α → Finset β) :
    ∃ t : Finset β, (∀ y ∈ Y, f y ⊆ t) ∧ ∀ y ∈ Y, g y ⊆ t := by
  classical
  exact ⟨Y.biUnion f ∪ Y.biUnion g, fun y hy => (Finset.subset_biUnion_of_mem f hy).trans Finset.subset_union_left,
    fun y hy => (Finset.subset_biUnion_of_mem g hy).trans Finset.subset_union_right⟩

section Labels

variable (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool) (hA : clean = true → A.tree.array.IsPositive)

/-- The raw functions of the solved atlas at finitely many labels grow over read sheets at most as the old ones, with their defects.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–127`. -/
def LabelsGrow (G : LiftedImplicitGraph S R B) (c : ℝ) (Y : Finset (Bool × PacketLabel m)) (t : Finset (OldItem m q)) (N N' : ℕ) : Prop :=
  ∀ y ∈ Y, ∀ (g : LiftedFunction G.Lift (n + k)) (U : Set (ComplexSpace (n + k))) (hU : IsOpen U),
    g = liftedCut ((G.atDepth y.1 y.2.1).pullback G.erase (labelRaw (contextSymbols S) A clean hA y.1 y.2)) U hU →
    ∀ (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) (V : LiftedEvaluation g D input) (z : ℂ), z ∈ D → ∀ (C size mass Λ : ℝ),
      SheetRead (contextSymbols S) A clean t N' c C size mass y.1 y.2.1 V.lift (input z) → 0 ≤ mass → (N' : ℝ) ≤ Λ →
      C ≤ Real.exp (Λ / (N' + 1)) → size ≤ Real.exp (Λ / (N' + 1)) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp Λ ∧
        ∀ i, ‖liftedDefect V w (.independent i) z‖ ≤ 2 * (mass * Real.exp Λ)

variable {A clean hA} in
/-- More derivatives of the old raw functions serve as well. -/
theorem LabelsGrow.mono {c : ℝ} {Y : Finset (Bool × PacketLabel m)} {t t' : Finset (OldItem m q)} {N N' N'' : ℕ}
    (h : LabelsGrow A clean hA G c Y t N N') (sub : t ⊆ t') (le : N' ≤ N'') : LabelsGrow A clean hA G c Y t' N N'' := by
  intro y hy g U hU same D input V z hz C size mass Λ read mass0 far hC hs
  have le' : (N' : ℝ) ≤ N'' := by exact_mod_cast le
  have up : Real.exp (Λ / (N'' + 1)) ≤ Real.exp (Λ / (N' + 1)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans far) (by positivity) (by linarith))
  exact h y hy g U hU same D input V z hz C size mass Λ (read.mono sub le le_rfl le_rfl le_rfl) mass0 (le'.trans far) (hC.trans up)
    (hs.trans up)

/-- The selected old labels for coverage and estimates are both fixed
before the order of differentiation. -/
def labelInventory {c : ℝ} (c0 : 0 < c) (y : Bool × PacketLabel m) : Finset (OldItem m q) :=
  coverItems (contextSymbols S) A clean hA y.1 y.2 ∪ growthExponents (contextSymbols S) A clean c0 y.1 y.2

theorem labelInventory_growth {c : ℝ} (c0 : 0 < c) (Y : Finset (Bool × PacketLabel m)) (N : ℕ) :
    ∃ N', LabelsGrow A clean hA G c Y (Y.biUnion (labelInventory (S := S) A clean hA c0)) N N' := by
  classical
  let τ := labelInventory (S := S) A clean hA c0
  have growth := fun y : Bool × PacketLabel m => read_growth (G := G) (contextSymbols S) A clean hA c0 y.1 y.2
  have sub (y) (hy : y ∈ Y) : growthExponents (contextSymbols S) A clean c0 y.1 y.2 ⊆ Y.biUnion τ :=
    Finset.subset_union_right.trans (Finset.subset_biUnion_of_mem τ hy)
  choose N' bounds using fun y => growth y N
  refine ⟨Y.sup N', fun y hy g U hU same D input V z hz C size mass Λ read mass0 far hC hs => ?_⟩
  have le : N' y ≤ Y.sup N' := Finset.le_sup hy
  have le' : (N' y : ℝ) ≤ (Y.sup N' : ℕ) := by exact_mod_cast le
  have up : Real.exp (Λ / ((Y.sup N' : ℕ) + 1)) ≤ Real.exp (Λ / (N' y + 1)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans far) (by positivity) (by linarith))
  exact bounds y g U hU same D input V z hz C size mass Λ
    (read.mono (sub y hy) le le_rfl le_rfl le_rfl) mass0 (le'.trans far) (hC.trans up) (hs.trans up)

/-- Finitely many labels of the solved core at one set of old labels.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,95–127`. -/
theorem exists_label_growth {c : ℝ} (c0 : 0 < c) (Y : Finset (Bool × PacketLabel m)) :
    ∃ t : Finset (OldItem m q), (∀ y ∈ Y, coverItems (contextSymbols S) A clean hA y.1 y.2 ⊆ t) ∧
      ∀ N, ∃ N', LabelsGrow A clean hA G c Y t N N' :=
  ⟨_, fun y hy => Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem
    (labelInventory (S := S) A clean hA c0) hy), labelInventory_growth A clean hA c0 Y⟩

theorem labelInventory_finite {c : ℝ} (c0 : 0 < c) :
    FiniteFactors (labelInventory (S := S) A clean hA c0) := by
  classical
  apply finiteFactors_of_exponents
  intro sign p r pos γ
  obtain ⟨U, read⟩ := readSet_prefixes (contextSymbols S) A clean hA sign p r pos γ
  obtain ⟨V, estimate⟩ := growthExponents_project (contextSymbols S) A clean c0 sign p r pos γ
  refine ⟨insert 0 (U ∪ V), fun α eq o ho => ?_⟩
  rcases Finset.mem_union.mp ho with coverage | growth
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp coverage
    refine ⟨x.1, ofPrefix p x.2, rfl, ?_⟩
    rcases Finset.mem_union.mp hx with selected | fixed
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (read α eq x selected))
    · have zero : x.2 = 0 := by
        rcases Finset.mem_insert.mp fixed with rfl | more
        · rfl
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp more
          rfl
      rw [zero, ofPrefix_zero, cut_zero]
      exact Finset.mem_insert_self _ _
  · obtain ⟨s, ν, h, mem⟩ := estimate α eq o growth
    exact ⟨s, ν, h, Finset.mem_insert_of_mem (Finset.mem_union_right _ mem)⟩

/-- Each label announces the old factors of its descendants at its
own depth. The same enlarged list pays all sheet estimates.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–127,1010–1075`. -/
theorem exists_label_items {c : ℝ} (c0 : 0 < c) :
    ∃ τ : Bool × PacketLabel m → Finset (OldItem m q),
      (∀ y, coverItems (contextSymbols S) A clean hA y.1 y.2 ⊆ τ y ∧
        ∀ z, LabelExtension y z → ∀ o ∈ τ z, o.rawPrefix y.2.1.val ∈ τ y) ∧
      ∀ (Y : Finset (Bool × PacketLabel m)) (N : ℕ), ∃ N', LabelsGrow A clean hA G c Y (Y.biUnion τ) N N' := by
  classical
  have finite := labelInventory_finite (S := S) A clean hA c0
  refine ⟨finite.complete, fun y => ⟨Finset.subset_union_left.trans (finite.contains y),
    fun _ sub _ mem => finite.prefix sub mem⟩, fun Y N => ?_⟩
  obtain ⟨N', grow⟩ := labelInventory_growth (G := G) A clean hA c0 Y N
  refine ⟨N', grow.mono (Finset.biUnion_subset.mpr fun y hy => ?_) le_rfl⟩
  exact (finite.contains y).trans (Finset.subset_biUnion_of_mem _ hy)

#print axioms labelInventory_finite
#print axioms exists_label_items

variable {A clean hA} in
/-- The order which pays label growth can increase with the finite label set and the length of the words, while
reading the same old labels. Source: `03-separation.tex:91–112`; `04-calculus.tex:95–127,288–304`. -/
theorem exists_monotoneLabelOrders {c : ℝ} (τ : Bool × PacketLabel m → Finset (OldItem m q))
    (reads : ∀ (Y : Finset (Bool × PacketLabel m)) (N : ℕ),
      ∃ M, LabelsGrow A clean hA G c Y (Y.biUnion τ) N M) :
    ∃ order : Finset (Bool × PacketLabel m) → ℕ → ℕ,
      (∀ {Y Z N N'}, Y ⊆ Z → N ≤ N' → order Y N ≤ order Z N') ∧
      ∀ Y N, LabelsGrow A clean hA G c Y (Y.biUnion τ) N (order Y N) := by
  classical
  choose order pays using fun y : Bool × PacketLabel m => reads {y}
  let bound (Y : Finset (Bool × PacketLabel m)) (N : ℕ) :=
    Y.sup fun y => (Finset.range (N + 1)).sup (order y)
  refine ⟨bound, ?_, ?_⟩
  · intro Y Z N N' sub le
    change Y.sup (fun y => (Finset.range (N + 1)).sup (order y)) ≤
      Z.sup (fun y => (Finset.range (N' + 1)).sup (order y))
    exact Finset.sup_le fun y hy => (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ le))).trans
      (Finset.le_sup (f := fun z => (Finset.range (N' + 1)).sup (order z)) (sub hy))
  · intro Y N y hy
    have read : LabelsGrow A clean hA G c {y} (τ y) N (order y N) := by
      simpa only [Finset.singleton_biUnion] using pays y N
    have index : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    have order_le : order y N ≤ bound Y N :=
      (Finset.le_sup (f := order y) index).trans (Finset.le_sup (f := fun z => (Finset.range (N + 1)).sup (order z)) hy)
    exact (read.mono (Finset.subset_biUnion_of_mem τ hy) order_le) y (Finset.mem_singleton_self y)

end Labels

/-- One number which is large against the logarithms of the constants of the bands. -/
theorem band_number {K σ : ℝ} (K0 : 0 < K) (one : 1 ≤ σ) (N : ℕ) :
    (N : ℝ) ≤ ((N + 1) * (2 * K) + N) * σ ∧ K ≤ Real.exp (((N + 1) * (2 * K) + N) * σ / (N + 1)) ∧
      Real.exp (K * σ + K) ≤ Real.exp (((N + 1) * (2 * K) + N) * σ / (N + 1)) := by
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : K * σ + K ≤ ((N + 1) * (2 * K) + N) * σ / (N + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg N0 (zero_le_one.trans one), mul_le_mul_of_nonneg_left one K0.le,
      mul_nonneg N0 (mul_nonneg K0.le (sub_nonneg.mpr one))]
  refine ⟨?_, ?_, Real.exp_le_exp.mpr key⟩
  · nlinarith [mul_nonneg N0 (sub_nonneg.mpr one), mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ N + 1) K0.le) (zero_le_one.trans one)]
  · refine (((lt_add_one K).le.trans (Real.add_one_le_exp K))).trans (Real.exp_le_exp.mpr (le_trans ?_ key))
    nlinarith

/-! ### The evaluation -/

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

variable {W : PacketRequest m n k b} {T : PacketTest F n b W}

/-- A flag evaluation of the solved core with its global cutoff on the whole line. -/
def sharpSeed (seed : PacketFlagEvaluation solved T) : PacketFlagEvaluation solved T :=
  { seed with
    cutoffDomain := fun _ => univ
    cutoff := fun _ => sigmoidEvaluation tag direction T.input }

/-- Labels which contain all requested occurrences of a request, the parents and the children of its transitions, and the zero
prefixes. Source: `03-separation.tex:91–112`; `04-calculus.tex:46–57,141–158`. -/
structure LabelsOf (W : PacketRequest m n k b) (Y Y' : Finset (Bool × PacketLabel m)) : Prop where
  main : ∀ sign α, W.RequestedMainLabel sign α → (sign, α) ∈ Y
  background : ∀ v ∈ W.domainUses, ∀ l, v.backgroundNode = some l → v.Owned → (v.sign, v.label) ∈ Y'
  zero : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ Y'

/-- Over the points at or below the sides all terminal labels are defined, at one determination for each sign.
Source: `04-calculus.tex:90–109,1068–1105`. -/
structure TerminalCovered (T : PacketTest F n b W) (last : Bool → G.Lift) (Y Y' : Finset (Bool × PacketLabel m)) (H : RateThreshold m) :
    Prop where
  main : ∀ sign (ν : Space m), (sign, PacketLabel.leaf m ν) ∈ Y → ∀ sign' j' z, z ∈ (T.geometry.room sign' j').belowSide →
    H.Ready T.path z.re → Nonempty (RepresentativeAt ((solved).raw sign (PacketLabel.leaf m ν)) (last sign) (T.input z))
  background : ∀ l sign (ν : Space m), (sign, PacketLabel.leaf m ν) ∈ Y' →
    NewBackgroundLabel solved (PacketRequest.empty W.ordinary) W l sign (PacketLabel.leaf m ν) →
    ∀ sign' j' z, z ∈ (T.geometry.room sign' j').belowSide →
    H.Ready T.path z.re →
      Nonempty (RepresentativeAt (((solved).backgroundAtlas l).raw sign (PacketLabel.leaf m ν)) (last sign) (T.input z))

variable {ι : Type} {A : ControlledPacketTests F b W ι}

/-- A label of the solved atlas below the last depth over a read sheet. -/
theorem band_covered {X : PacketAtlas Tag F (n + q) (Fin.append b u)} {cleanX : Bool} (hX : cleanX = true → X.tree.array.IsPositive)
    {t : Finset (OldItem m q)} {N : ℕ} {c C size mass : ℝ} (c0 : 0 < c) {sign : Bool} {j : Fin m} (α : Space j.val) {L : G.Lift}
    {y : ComplexSpace (n + k)} (read : SheetRead (contextSymbols S) X cleanX t N c C size mass sign j.castSucc L y)
    (sub : coverItems (contextSymbols S) X cleanX hX sign ⟨j.castSucc, α⟩ ⊆ t) :
    Nonempty (RepresentativeAt ((labelAtlas G (scalarLabels G X cleanX hX)).raw sign ⟨j.castSucc, α⟩) L y) := by
  have covered := SheetRead.covered (x := ⟨j.castSucc, α⟩) hX read c0 sub
  rw [labelAtlas_raw_of_ne G (scalarLabels G X cleanX hX) sign (α := ⟨j.castSucc, α⟩) (Fin.castSucc_lt_last j).ne]
  exact covered

/-- The points of an owned occurrence of a label below the last depth lie at or below the side of the band of the label. -/
theorem owned_below {T : PacketTest F n b W} {v : PacketDomainUse m} (owned : v.Owned) {z : ℂ}
    (hz : z ∈ T.ownerRegion v.sign v.owner v.region) {j : Fin m} (same : v.label.1 = j.castSucc) :
    z ∈ (T.geometry.room v.sign j).belowSide := by
  have value : v.label.1.val = j.val := congrArg Fin.val same
  rcases owned with own | ⟨own, region⟩ | last
  · have e : v.owner = j := Fin.ext (own.trans value)
    rw [← e]
    exact ownerRegion_below T hz
  · have next : v.owner.val + 1 < m := by
      rw [own, value]
      exact j.isLt
    have e : (⟨v.owner.val + 1, next⟩ : Fin m) = j := Fin.ext (own.trans value)
    rw [← e]
    rw [region] at hz
    exact fringe_below_next T next hz
  · exact absurd (last.symm.trans value) j.isLt.ne'

theorem label_cases (α : PacketLabel m) : (∃ (j : Fin m) (β : Space j.val), α = ⟨j.castSucc, β⟩) ∨ ∃ ν, α = PacketLabel.leaf m ν := by
  obtain ⟨p, β⟩ := α
  refine Fin.lastCases (fun β => ?_) (fun j β => ?_) p β
  · exact Or.inr ⟨β, rfl⟩
  · exact Or.inl ⟨j, β, rfl⟩

/-- At read sheets a listed label is defined at the points of its band, or below any side at the last depth.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,95–109,141–158`. -/
theorem main_defined {Y Y' : Finset (Bool × PacketLabel m)} {t : Finset (OldItem m q)} {N : ℕ} {c C₀ : ℝ} (c0 : 0 < c)
    {H : RateThreshold m} {mark : ι → Bool → Fin m → G.Lift} {last : ι → Bool → G.Lift} {size mass : ι → Bool → Fin m → ℂ → ℝ}
    (sub : ∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t)
    (main : BandsRead C.toPacketAtlas clean A mark t N H c C₀ size mass)
    (terminal : ∀ i, TerminalCovered D path C clean hC inside marks tag direction lists (A.test i) (last i) Y Y' H)
    {i : ι} {sign : Bool} {α : PacketLabel m} (asked : (sign, α) ∈ Y) {z : ℂ} (ready : H.Ready (A.test i).path z.re)
    (below : ∀ j : Fin m, α.1 = j.castSucc → z ∈ ((A.test i).geometry.room sign j).belowSide)
    {sign' : Bool} {j' : Fin m} (any : z ∈ ((A.test i).geometry.room sign' j').belowSide) :
    Nonempty (RepresentativeAt ((solved).raw sign α) (labelMark (mark i) (last i) sign α) ((A.test i).input z)) := by
  rcases label_cases α with ⟨j, β, rfl⟩ | ⟨ν, rfl⟩
  · rw [labelMark_band]
    have read : SheetRead (contextSymbols S) C.toPacketAtlas clean t N c C₀ (size i sign j z) (mass i sign j z) sign j.castSucc
        (mark i sign j) ((A.test i).input z) := main i sign j z (below j rfl) ready
    have covered := band_covered (X := C.toPacketAtlas) (cleanX := clean) hC c0 β read (sub (sign, ⟨j.castSucc, β⟩) asked)
    exact covered
  · rw [labelMark_leaf]
    exact (terminal i).main sign ν asked sign' j' z any ready

theorem back_defined {Y Y' : Finset (Bool × PacketLabel m)} {t' : Finset (OldItem m q)} {N : ℕ} {c C₀ : ℝ} (c0 : 0 < c)
    {H : RateThreshold m} {mark : ι → Bool → Fin m → G.Lift} {last : ι → Bool → G.Lift} {size mass : ι → Bool → Fin m → ℂ → ℝ} {l : Fin m}
    (sub : ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t')
    (back : BandsRead (C.backgroundAtlas l) true A mark t' N H c C₀ size mass)
    (terminal : ∀ i, TerminalCovered D path C clean hC inside marks tag direction lists (A.test i) (last i) Y Y' H)
    {i : ι} {sign : Bool} {α : PacketLabel m} (asked : (sign, α) ∈ Y')
    (needed : α.1 = Fin.last m → NewBackgroundLabel solved (PacketRequest.empty W.ordinary) W l sign α)
    {z : ℂ} (ready : H.Ready (A.test i).path z.re)
    (below : ∀ j : Fin m, α.1 = j.castSucc → z ∈ ((A.test i).geometry.room sign j).belowSide)
    {sign' : Bool} {j' : Fin m} (any : z ∈ ((A.test i).geometry.room sign' j').belowSide) :
    Nonempty (RepresentativeAt (((solved).backgroundAtlas l).raw sign α) (labelMark (mark i) (last i) sign α) ((A.test i).input z)) := by
  rcases label_cases α with ⟨j, β, rfl⟩ | ⟨ν, rfl⟩
  · rw [labelMark_band]
    have read : SheetRead (contextSymbols S) (C.backgroundAtlas l) true t' N c C₀ (size i sign j z) (mass i sign j z) sign j.castSucc
        (mark i sign j) ((A.test i).input z) := back i sign j z (below j rfl) ready
    have covered := band_covered (X := C.backgroundAtlas l) (cleanX := true) (fun _ => C.background_positive l) c0 β read
      (sub (sign, ⟨j.castSucc, β⟩) asked)
    exact covered
  · rw [labelMark_leaf]
    exact (terminal i).background l sign ν asked (needed rfl) sign' j' z any ready

/-- At read sheets all requested occurrences are defined. Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,95–109,141–158`. -/
theorem marked_of_reads {Y Y' : Finset (Bool × PacketLabel m)} (labels : LabelsOf W Y Y') {t t' : Finset (OldItem m q)} {N : ℕ}
    {c C₀ : ℝ} (c0 : 0 < c) {H : RateThreshold m} {mark : ι → Bool → Fin m → G.Lift} {last : ι → Bool → G.Lift}
    {size mass size' mass' : ι → Bool → Fin m → ℂ → ℝ}
    (sub : ∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t)
    (sub' : ∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t')
    (main : BandsRead C.toPacketAtlas clean A mark t N H c C₀ size mass)
    (back : ∀ l, BandsRead (C.backgroundAtlas l) true A mark t' N H c C₀ size' mass')
    (terminal : ∀ i, TerminalCovered D path C clean hC inside marks tag direction lists (A.test i) (last i) Y Y' H)
    (i : ι) (z : ℂ) (hz : (A.test i).InWindow H z.re) : MarkedAt solved (A.test i) (mark i) (last i) z := by
  refine ⟨fun sign α demand => ?_, fun v hv l node owned region => ?_⟩
  · have asked := labels.main sign α (requested_of_demand demand)
    obtain ⟨sign', j', any⟩ : ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').belowSide := by
      rcases demand with ⟨j', _, _, _, region⟩ | ⟨v, _, _, _, _, _, region⟩
      · exact ⟨_, _, ownerRegion_below _ region⟩
      · exact ⟨_, _, ownerRegion_below _ region⟩
    refine main_defined D path C clean hC inside marks tag direction lists c0 sub main terminal asked hz.2 (fun j e => ?_) any
    rcases demand with ⟨j', β', e', _, region⟩ | ⟨v, _, _, rfl, e', owned, region⟩
    · have same : j = j' := Fin.castSucc_injective _ (e.symm.trans (congrArg Sigma.fst e'))
      rw [same]
      exact ownerRegion_below _ region
    · exact owned_below owned region ((congrArg Sigma.fst e').trans e)
  · exact back_defined D path C clean hC inside marks tag direction lists c0 (sub' l) (back l) terminal
      (labels.background v hv l node owned) (fun _ => Or.inr (Or.inl ⟨v, hv, List.not_mem_nil, node, rfl, rfl⟩))
      hz.2 (fun j e => owned_below owned region e) (ownerRegion_below _ region)

end Core

#print axioms exists_label_growth
#print axioms exists_monotoneLabelOrders
#print axioms marked_of_reads

end Hilbert16.CleanRoom.Series
