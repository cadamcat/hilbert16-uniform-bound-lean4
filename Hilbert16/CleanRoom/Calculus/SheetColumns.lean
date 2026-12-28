import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TubeSheets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.ColumnTaylor
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.SheetHeights
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.TestColumns
import Hilbert16.CleanRoom.Calculus.VerticalAnalyticTaylor
import Hilbert16.CleanRoom.Calculus.VerticalTrialTaylor
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # Taylor accuracy of the recorded sheets along a column

The recorded sheets of one mark, read along a vertical column, differ from the Taylor polynomial of the real branch
by a map whose first derivatives vanish on the real ray and whose highest derivative is bounded in every band. The
sheets of adjacent bands differ by a power of the height. So the difference and its derivatives have the order of
the Taylor polynomial.
Source: `04-calculus.tex:664–669,856–887,971–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagContours (atHeight_re atHeight_im abs_atHeight_im signedHeight_atHeight)
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {X : CentreScheme F n q}
  {K : SheetRule Tag m n k q}

theorem residualCurveJet_congr {f g : ℝ → ComplexSpace q} {t : ℝ} (h : f =ᶠ[𝓝 t] g) (a : ℕ) :
    residualCurveJet a f t = residualCurveJet a g t := by
  have := h.iteratedDeriv_eq a
  simpa only [residualCurveJet, iteratedDeriv_eq_iterate] using this

theorem residualCurveJet_sub {f g : ℝ → ComplexSpace q} {t : ℝ} {a : ℕ} (hf : ContDiffAt ℝ a f t) (hg : ContDiffAt ℝ a g t) :
    residualCurveJet a (fun v => f v - g v) t = residualCurveJet a f t - residualCurveJet a g t := by
  have := iteratedDeriv_fun_sub hf hg
  simpa only [residualCurveJet, iteratedDeriv_eq_iterate] using this

/-- The derivatives of a map along a vertical curve of a free path are bounded by its derivatives in the ordinary
and in the earliest free directions. Source: `04-calculus.tex:101–109,588–605,856–887`. -/
theorem vectorColumn_jet_le {N : ℕ} {B C M : ℝ} {logs : Fin k → ℝ} {j : Fin m} {Y : ℝ → ComplexSpace (n + k)} {t : ℝ}
    (curve : ColumnCurve F N B C logs j Y t) (logs0 : ∀ l, 0 ≤ logs l)
    (logOrder : ∀ l l', F.freeNode l ≤ F.freeNode l' → logs l' ≤ logs l)
    (B1 : 1 ≤ B) (C0 : 0 ≤ C) (M0 : 0 ≤ M) {U : Set ℝ} (openU : IsOpen U) (inside : t ∈ U)
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) Y U) {g : ComplexSpace (n + k) → ComplexSpace q} {V : Set (ComplexSpace (n + k))}
    (openV : IsOpen V) (place : Y t ∈ V) (outer : ContDiffOn ℝ (⊤ : ℕ∞) g V)
    (words : ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
      ‖complexVectorJet word g (Y t)‖ ≤ M ∧
      ∀ l, (∃ slot ∈ word, slot ∈ freeSlots n k l) →
        (j ≤ F.freeNode l → Real.exp ((N : ℝ) * C * logs l) * ‖complexVectorJet word g (Y t)‖ ≤ M) ∧
          (F.freeNode l < j → complexVectorJet word g (Y t) = 0))
    {s : ℕ} (low : s ≤ N) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => g (Y v)) t ∧
      ‖residualCurveJet s (fun v => g (Y v)) t‖ ≤ columnFactor (n + k) N * (B ^ N * M) := by
  have factor0 : 0 ≤ columnFactor (n + k) N * (B ^ N * M) := by
    have := columnFactor_positive (n + k) N
    positivity
  have composite : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => g (Y v)) t :=
    (outer.contDiffAt (openV.mem_nhds place)).comp t (smooth.contDiffAt (openU.mem_nhds inside))
  refine ⟨composite, (pi_norm_le_iff_of_nonneg factor0).mpr fun i => ?_⟩
  rw [residualCurveJet_apply (composite.of_le (by exact_mod_cast le_top)) i]
  refine columnJet_le (f := fun y => g y i) curve logs0 logOrder B1 C0 M0 openU inside smooth openV place
    (contDiffOn_pi.mp outer i) (fun word short => ?_) low
  obtain ⟨plain, free⟩ := words word short
  have component : ‖complexIndependentJet word (fun y => g y i) (Y t)‖ ≤ ‖complexVectorJet word g (Y t)‖ :=
    norm_le_pi_norm (complexVectorJet word g (Y t)) i
  refine ⟨fun _ => component.trans plain, fun l first => ?_⟩
  obtain ⟨imaginary, member⟩ := first.1
  obtain ⟨kept, early⟩ := free l ⟨_, member, rfl⟩
  exact ⟨fun h => (mul_le_mul_of_nonneg_left component (Real.exp_pos _).le).trans (kept h),
    fun h => congrFun (early h) i⟩

theorem complexVectorJet_sub {d : ℕ} {f g : ComplexSpace d → ComplexSpace q} {V : Set (ComplexSpace d)} (openV : IsOpen V)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) (word : List (ComplexDerivativeSlot d))
    {y : ComplexSpace d} (hy : y ∈ V) :
    complexVectorJet word (fun y => f y - g y) y = complexVectorJet word f y - complexVectorJet word g y := by
  funext i
  exact Hilbert16.PacketCalculus.independentJet_sub openV (contDiffOn_pi.mp hf i) (contDiffOn_pi.mp hg i) word hy

variable (S X K) in
/-- The recorded root of one mark at the heights of a column, where there is one. -/
def recordedColumn {R : PacketRequest m n k b} (T : PacketTest F n b R) (mark : Fin m → PathLift Tag k) (sign : Bool)
    (t : ℝ) (j : Fin m) (v : ℝ) : ComplexSpace q := by
  classical
  exact if h : ∃ sheet : TestedSheet P sign j (T.input (atHeight sign t v)), RecordedSheet S X K sign j (mark j) sheet
    then h.choose.graph (T.input (atHeight sign t v)) else 0

/-- Near a height with a recorded sheet the recorded root is this sheet. Source: `04-calculus.tex:913–939`. -/
theorem recordedColumn_germ (unique : RecordsUnique P X) {R : PacketRequest m n k b} (T : PacketTest F n b R)
    {mark : Fin m → PathLift Tag k} {sign : Bool} {t : ℝ} {j : Fin m} {v : ℝ} (inside : v ∈ columnHeights T sign t)
    {sheet : TestedSheet P sign j (T.input (atHeight sign t v))} (recorded : RecordedSheet S X K sign j (mark j) sheet) :
    recordedColumn S X K T mark sign t j =ᶠ[𝓝 v] fun w => sheet.graph (T.input (atHeight sign t w)) := by
  classical
  have continuous : ContinuousAt (fun w => T.input (atHeight sign t w)) v :=
    (contDiffAt_fst.comp v ((columnState_smooth T (fun _ => (0 : Space 0)) 0 sign t).contDiffAt
      ((columnHeights_open T sign t).mem_nhds inside))).continuousAt
  filter_upwards [continuous.eventually (sheet.domain_open.mem_nhds sheet.contains)] with w hw
  let near : TestedSheet P sign j (T.input (atHeight sign t w)) := { sheet with contains := hw }
  have here : RecordedSheet S X K sign j (mark j) near :=
    ⟨recorded.lift, recorded.first, recorded.recorded, recorded.kept⟩
  have h : ∃ sheet : TestedSheet P sign j (T.input (atHeight sign t w)), RecordedSheet S X K sign j (mark j) sheet :=
    ⟨near, here⟩
  unfold recordedColumn
  rw [dif_pos h]
  exact (h.choose_spec.germ unique here).eq_of_nhds

/-- The recorded sheets of a mark have, with their vertical derivatives, the order of accuracy of the Taylor
polynomial of the real branch. Source: `04-calculus.tex:664–669,856–887,971–996`. -/
theorem sheetColumn_jet_le (unique : RecordsUnique P X) {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (branch : Space (n + k) → Space q) {mark : Fin m → PathLift Tag k} {sign : Bool} {t : ℝ}
    (cut : T.workingAnchor - R.backstep < t) {N : ℕ} (N1 : 1 ≤ N) {B C M drop ε L D : ℝ} (B1 : 1 ≤ B) (C0 : 0 ≤ C)
    (M0 : 0 ≤ M) (drop0 : 0 ≤ drop) (ε0 : 0 ≤ ε) (εM : ε ≤ M) (L0 : 0 ≤ L) (D0 : 0 ≤ D)
    (logs0 : ∀ j, 0 ≤ T.path.referenceLog j t) (logOrder : ∀ i j, i ≤ j → T.path.referenceLog j t ≤ T.path.referenceLog i t)
    (curve : ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ usablePacketBand T sign j →
      ColumnCurve F N B C (fun l => T.path.referenceLog (F.freeNode l) t) j (fun v => T.input (atHeight sign t v)) v)
    (short : ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ usablePacketBand T sign j → v ≤ 1)
    (heights : ∀ j v, atHeight sign t v ∈ (T.geometry.room sign j).collar → ∀ a ≤ N,
      Real.exp (-drop * T.path.referenceLog j t) ≤ L * v ^ a)
    (present : ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ usablePacketBand T sign j →
      ∃ sheet : TestedSheet P sign j (T.input (atHeight sign t v)), RecordedSheet S X K sign j (mark j) sheet)
    (bounds : ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ usablePacketBand T sign j →
      ∀ sheet : TestedSheet P sign j (T.input (atHeight sign t v)), RecordedSheet S X K sign j (mark j) sheet →
        SheetBounds sheet N M (N * C + drop) ε (fun l => T.path.referenceLog (F.freeNode l) t))
    (seam : ∀ v, 0 < v → ∀ (j : Fin m) (h : j.val + 1 < m), atHeight sign t v ∈ usablePacketBand T sign j →
      (T.geometry.room sign j).good t - (T.geometry.room sign j).collarWidth t < v →
      ∀ sheet : TestedSheet P sign j (T.input (atHeight sign t v)), RecordedSheet S X K sign j (mark j) sheet →
      ∀ sheet' : TestedSheet P sign ⟨j.val + 1, h⟩ (T.input (atHeight sign t v)),
        RecordedSheet S X K sign ⟨j.val + 1, h⟩ (mark ⟨j.val + 1, h⟩) sheet' →
        ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N →
          ‖complexVectorJet word sheet.graph (T.input (atHeight sign t v)) -
            complexVectorJet word sheet'.graph (T.input (atHeight sign t v))‖ ≤
              ε * Real.exp (-(N * C + drop) * T.path.referenceLog j t))
    {first : Fin m} (first0 : first.val = 0)
    (start : ∃ sheet : TestedSheet P sign first (T.input (t : ℂ)), RecordedSheet S X K sign first (mark first) sheet ∧
      ∀ᶠ x : ℝ in 𝓝 t, sheet.graph (T.input (x : ℂ)) = Blueprint.complexify (branch (packetRealSourcePath T x)))
    (jets : ∀ a ≤ N - 1, ∀ l, ‖realJet a (fun s => (branch (packetRealSourcePath T s) l : ℂ)) t‖ ≤ D)
    {j : Fin m} {v : ℝ} (v0 : 0 < v) (target : atHeight sign t v ∈ usablePacketBand T sign j)
    (sheet : TestedSheet P sign j (T.input (atHeight sign t v))) (recorded : RecordedSheet S X K sign j (mark j) sheet)
    {a : ℕ} (low : a < N) :
    ‖residualCurveJet a (fun w => sheet.graph (T.input (atHeight sign t w)) -
        branchTaylor branch T (N - 1) (atHeight sign t w)) v‖ ≤
      ((columnFactor (n + k) N * (B ^ N * M) + N * D) +
        (m * N : ℕ) * (columnFactor (n + k) N * (B ^ N * (ε * L)))) * v ^ (N - a) := by
  classical
  let G := T.geometry
  let Y : ℝ → ComplexSpace (n + k) := fun v => T.input (atHeight sign t v)
  let taylor : ℝ → ComplexSpace q := fun v => branchTaylor branch T (N - 1) (atHeight sign t v)
  let U := columnHeights T sign t
  have openU : IsOpen U := columnHeights_open T sign t
  have smoothY : ContDiffOn ℝ (⊤ : ℕ∞) Y U :=
    contDiff_fst.comp_contDiffOn (columnState_smooth T (fun _ => (0 : Space 0)) 0 sign t)
  have smoothT : ContDiff ℝ (⊤ : ℕ∞) taylor := branchTaylor_contDiff_vertical branch T (N - 1) sign t
  let value (j : Fin m) (v : ℝ) : ComplexSpace q := recordedColumn S X K T mark sign t j v - taylor v
  have logs0' (l : Fin k) : 0 ≤ T.path.referenceLog (F.freeNode l) t := logs0 _
  have logOrder' (l l' : Fin k) (h : F.freeNode l ≤ F.freeNode l') :
      T.path.referenceLog (F.freeNode l') t ≤ T.path.referenceLog (F.freeNode l) t := logOrder _ _ h
  have factor0 := columnFactor_positive (n + k) N
  have B0 : 0 ≤ B := zero_le_one.trans B1
  have smoothG {j : Fin m} {v : ℝ} (sheet : TestedSheet P sign j (Y v)) (inside : v ∈ U) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun w => sheet.graph (Y w)) v :=
    (sheet.graph_smooth.contDiffAt (sheet.domain_open.mem_nhds sheet.contains)).comp v
      (smoothY.contDiffAt (openU.mem_nhds inside))
  -- the germ of the difference at a height with a recorded sheet
  have germ {j : Fin m} {v : ℝ} (inside : v ∈ U) {sheet : TestedSheet P sign j (Y v)}
      (recorded : RecordedSheet S X K sign j (mark j) sheet) :
      value j =ᶠ[𝓝 v] fun w => sheet.graph (Y w) - taylor w := by
    filter_upwards [recordedColumn_germ unique T inside recorded] with w hw
    change recordedColumn S X K T mark sign t j w - taylor w = _
    rw [hw]
  have interior (v : ℝ) (v0 : 0 < v) (j : Fin m) (band : atHeight sign t v ∈ (G.room sign j).belowSide) :
      ContDiffAt ℝ N (value j) v ∧ ‖residualCurveJet N (value j) v‖ ≤ columnFactor (n + k) N * (B ^ N * M) + N * D := by
    have inside : v ∈ U := columnHeights_of_room T band.1
    obtain ⟨sheet, recorded⟩ := present v v0 j band
    have bound := bounds v v0 j band sheet recorded
    have own := germ inside recorded
    have smooth := (smoothG sheet inside).sub smoothT.contDiffAt
    refine ⟨(smooth.of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq own, ?_⟩
    rw [residualCurveJet_congr own, residualCurveJet_sub ((smoothG sheet inside).of_le (by exact_mod_cast le_top))
      (smoothT.contDiffAt.of_le (by exact_mod_cast le_top))]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (vectorColumn_jet_le (curve v v0 j band) logs0' logOrder' B1 C0 M0 openU inside smoothY sheet.domain_open
        sheet.contains sheet.graph_smooth (fun word less => ⟨bound.jets word less, fun l hl => ⟨fun kept => ?_, fun early =>
          bound.early word less l hl early⟩⟩) le_rfl).2
      refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
        ((bound.free word less l hl kept).trans εM)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right drop0) (logs0' l)
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [residualCurveJet_apply (smoothT.contDiffAt.of_le (by exact_mod_cast le_top)) i]
      have height : |v| ≤ 1 := by rw [abs_of_pos v0]; exact short v v0 j band
      have h := branchTaylor_verticalJet_norm_le branch T (N - 1) N sign t i height fun a ha => jets a ha i
      have count : (((N - 1 : ℕ) : ℝ) + 1) = N := by exact_mod_cast Nat.sub_add_cancel N1
      rwa [count] at h
  have step (v : ℝ) (v0 : 0 < v) (j j' : Fin m) (next : j'.val = j.val + 1)
      (collar : atHeight sign t v ∈ (G.room sign j).collar) (band : atHeight sign t v ∈ (G.room sign j).belowSide)
      (a : ℕ) (low : a < N) : ‖residualCurveJet a (value j') v - residualCurveJet a (value j) v‖ ≤
        columnFactor (n + k) N * (B ^ N * (ε * L)) * v ^ (N - a) := by
    have h : j.val + 1 < m := next ▸ j'.isLt
    have eq : j' = ⟨j.val + 1, h⟩ := Fin.ext next
    subst eq
    have inside : v ∈ U := columnHeights_of_room T band.1
    have high : (G.room sign j).good t - (G.room sign j).collarWidth t < v := by
      have h := collar.2
      rw [atHeight_re, signedHeight_atHeight, abs_lt] at h
      linarith [h.1]
    have band' : atHeight sign t v ∈ usablePacketBand T sign ⟨j.val + 1, h⟩ :=
      usablePacketBand_next T band (by rw [atHeight_re, signedHeight_atHeight]; exact high) h
    obtain ⟨sheet, recorded⟩ := present v v0 j band
    obtain ⟨sheet', recorded'⟩ := present v v0 _ band'
    have bound := bounds v v0 j band sheet recorded
    have bound' := bounds v v0 _ band' sheet' recorded'
    have small := seam v v0 j h band high sheet recorded sheet' recorded'
    have order : (a : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have taylorA : ContDiffAt ℝ a taylor v := smoothT.contDiffAt.of_le order
    have sheetA : ContDiffAt ℝ a (fun w => sheet.graph (Y w)) v := (smoothG sheet inside).of_le order
    have sheetA' : ContDiffAt ℝ a (fun w => sheet'.graph (Y w)) v := (smoothG sheet' inside).of_le order
    rw [residualCurveJet_congr (germ inside recorded), residualCurveJet_congr (germ inside recorded'),
      residualCurveJet_sub sheetA taylorA, residualCurveJet_sub sheetA' taylorA, sub_sub_sub_cancel_right,
      ← residualCurveJet_sub sheetA' sheetA]
    let V := sheet'.domain ∩ sheet.domain
    have openV : IsOpen V := sheet'.domain_open.inter sheet.domain_open
    have place : Y v ∈ V := ⟨sheet'.contains, sheet.contains⟩
    have smooth' := sheet'.graph_smooth.mono (inter_subset_left : V ⊆ sheet'.domain)
    have smooth := sheet.graph_smooth.mono (inter_subset_right : V ⊆ sheet.domain)
    have weightNonneg : 0 ≤ (N : ℝ) * C + drop := by positivity
    have total := (vectorColumn_jet_le (M := ε * Real.exp (-drop * T.path.referenceLog j t))
      (curve v v0 j band) logs0' logOrder' B1 C0 (by positivity) openU inside smoothY openV place (smooth'.sub smooth)
      (fun word less => by
        have value_ : complexVectorJet word (fun y => sheet'.graph y - sheet.graph y) (Y v) =
            complexVectorJet word sheet'.graph (Y v) - complexVectorJet word sheet.graph (Y v) :=
          complexVectorJet_sub openV smooth' smooth word place
        have near := small word less
        rw [norm_sub_rev] at near
        have value' : complexVectorJet word (fun x => sheet'.graph x - sheet.graph x) (T.input (atHeight sign t v)) =
            complexVectorJet word sheet'.graph (Y v) - complexVectorJet word sheet.graph (Y v) := value_
        change ‖complexVectorJet word (fun x => sheet'.graph x - sheet.graph x) (T.input (atHeight sign t v))‖ ≤ _ ∧ _
        rw [value']
        have split : Real.exp (-(N * C + drop) * T.path.referenceLog j t) =
            Real.exp (-(N * C * T.path.referenceLog j t)) * Real.exp (-drop * T.path.referenceLog j t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        refine ⟨near.trans ?_, fun l hl => ⟨fun kept => ?_, fun early => ?_⟩⟩
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ε0
          have : 0 ≤ (N : ℝ) * C * T.path.referenceLog j t := by have := logs0 j; positivity
          linarith
        · have scale : Real.exp (N * C * T.path.referenceLog (F.freeNode l) t) ≤ Real.exp (N * C * T.path.referenceLog j t) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (logOrder _ _ kept) (by positivity))
          calc _ ≤ Real.exp (N * C * T.path.referenceLog j t) *
                (ε * Real.exp (-(N * C + drop) * T.path.referenceLog j t)) :=
              mul_le_mul scale near (norm_nonneg _) (Real.exp_pos _).le
            _ = ε * Real.exp (-drop * T.path.referenceLog j t) *
                (Real.exp (N * C * T.path.referenceLog j t) * Real.exp (-(N * C * T.path.referenceLog j t))) := by
              rw [split]; ring
            _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        · have later : F.freeNode l < (⟨j.val + 1, h⟩ : Fin m) := by
            change (F.freeNode l).val < j.val + 1
            have : (F.freeNode l).val < j.val := early
            omega
          rw [bound'.early word less l hl later, bound.early word less l hl early, sub_zero]) low.le).2
    refine total.trans ?_
    have paid := heights j v collar (N - a) (Nat.sub_le _ _)
    calc columnFactor (n + k) N * (B ^ N * (ε * Real.exp (-drop * T.path.referenceLog j t)))
        ≤ columnFactor (n + k) N * (B ^ N * (ε * (L * v ^ (N - a)))) := by gcongr
      _ = _ := by ring
  -- the start on the real ray
  have pathStart : T.path.start < t := T.path_backstep.trans_lt cut
  have real : (t : ℂ) ∈ T.ordinary.domain := PacketTest.real_mem_domain T cut
  have atZero : atHeight sign t 0 = (t : ℂ) := by simp [atHeight]
  have insideZero : (0 : ℝ) ∈ U := by
    change atHeight sign t 0 ∈ T.ordinary.domain ∩ T.path.domain
    rw [atZero]
    exact ⟨real, T.path.ray t pathStart⟩
  obtain ⟨sheet₀, recorded₀, along⟩ := start
  have startAt : ∃ sheet : TestedSheet P sign first (Y 0), RecordedSheet S X K sign first (mark first) sheet ∧
      sheet.graph = sheet₀.graph := by
    have move : ∀ {y : ComplexSpace (n + k)}, T.input (t : ℂ) = y → ∃ sheet : TestedSheet P sign first y,
        RecordedSheet S X K sign first (mark first) sheet ∧ sheet.graph = sheet₀.graph := by
      rintro _ rfl
      exact ⟨sheet₀, recorded₀, rfl⟩
    exact move (by change _ = T.input (atHeight sign t 0); rw [atZero])
  obtain ⟨sheet₁, recorded₁, graph₁⟩ := startAt
  have ownZero := germ insideZero recorded₁
  have smoothZero : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => sheet₁.graph (Y w) - taylor w) 0 :=
    (smoothG sheet₁ insideZero).sub smoothT.contDiffAt
  have zero (a : ℕ) (low : a < N) : residualCurveJet a (value first) 0 = 0 := by
    have order : (a : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    rw [residualCurveJet_congr ownZero, residualCurveJet_sub ((smoothG sheet₁ insideZero).of_le order)
      (smoothT.contDiffAt.of_le order), sub_eq_zero]
    funext i
    rw [residualCurveJet_apply ((smoothG sheet₁ insideZero).of_le order) i,
      residualCurveJet_apply (smoothT.contDiffAt.of_le order) i]
    let f : ℂ → ℂ := fun z => sheet₀.graph (T.input z) i
    have analytic : AnalyticAt ℂ f (t : ℂ) := by
      have h := (sheet₀.root_holomorphic first0 _ sheet₀.contains).comp
        (Hilbert16.PacketCalculus.PacketTest.input_analyticAt T real (T.path.ray t pathStart))
      exact analyticAt_pi_iff.mp h i
    have match_ := analytic_verticalJet_matches_realTaylor analytic
      (g := fun s => (branch (packetRealSourcePath T s) i : ℂ))
      (along.mono fun x hx => congrFun hx i) sign (N := N - 1) (a := a) (by omega)
    have left : (fun w => sheet₁.graph (Y w) i) = fun w => f (atHeight sign t w) := by rw [graph₁]
    have right : (fun w => taylor w i) =
        fun w => realTaylor (N - 1) (fun s => (branch (packetRealSourcePath T s) i : ℂ)) t (lateralSign sign * w) := by
      funext w
      simp only [taylor, branchTaylor, atHeight_re, atHeight_im, packetRealSourcePath]
    rw [left, right]
    exact match_
  have final := columnPieces_jet_le G (sign := sign) (t := t) (N := N) value
    (H := columnFactor (n + k) N * (B ^ N * M) + N * D) (D := columnFactor (n + k) N * (B ^ N * (ε * L)))
    (by positivity) (by positivity) first0
    ((smoothZero.of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq ownZero) zero interior step v0 target low
  rwa [residualCurveJet_congr (germ (columnHeights_of_room T target.1) recorded)] at final

#print axioms vectorColumn_jet_le
#print axioms recordedColumn_germ
#print axioms sheetColumn_jet_le

end Hilbert16.CleanRoom
