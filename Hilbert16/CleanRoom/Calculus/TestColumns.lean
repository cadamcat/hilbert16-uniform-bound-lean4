import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.ColumnResidual
import Hilbert16.CleanRoom.Calculus.GraphComparisonVerticalJets
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.CleanRoom.Calculus.VerticalTrialTaylor
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The vertical curves of the tests of a family

Over one real column the input of a test and the Taylor polynomial of the branch form a vertical curve. The
derivatives of its ordinary part are bounded for the whole family, and those of its free inputs are paid by
their logarithms.
Source: `04-calculus.tex:46–57,101–109,588–605,825–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology ContDiff

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The input of a test and the Taylor polynomial of a branch over one real column.
Source: `04-calculus.tex:825–869`. -/
def columnState (T : PacketTest F n b R) (branch : Space (n + k) → Space q) (M : ℕ) (sign : Bool) (t v : ℝ) :
    ComplexSpace (n + k) × ComplexSpace q :=
  (T.input (atHeight sign t v), branchTaylor branch T M (atHeight sign t v))

/-- The heights of a column at which the test is defined. -/
def columnHeights (T : PacketTest F n b R) (sign : Bool) (t : ℝ) : Set ℝ :=
  {v | atHeight sign t v ∈ T.ordinary.domain ∩ T.path.domain}

private theorem atHeight_smooth (sign : Bool) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => atHeight sign t v) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (t : ℂ) + Complex.I * ((lateralSign sign : ℂ) * Complex.ofRealCLM v))
  exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff))

theorem columnHeights_open (T : PacketTest F n b R) (sign : Bool) (t : ℝ) : IsOpen (columnHeights T sign t) :=
  (T.ordinary.domain_open.inter T.path.domain_open).preimage (atHeight_smooth sign t).continuous

theorem columnState_smooth (T : PacketTest F n b R) (branch : Space (n + k) → Space q) (M : ℕ) (sign : Bool) (t : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (columnState T branch M sign t) (columnHeights T sign t) := by
  intro v hv
  have input : AnalyticAt ℂ T.input (atHeight sign t v) :=
    Hilbert16.PacketCalculus.PacketTest.input_analyticAt T hv.1 hv.2
  have first : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => T.input (atHeight sign t v)) v :=
    ContDiffAt.comp v ((input.restrictScalars (𝕜 := ℝ)).contDiffAt) (atHeight_smooth sign t).contDiffAt
  exact (first.prodMk (branchTaylor_contDiff_vertical branch T M sign t).contDiffAt).contDiffWithinAt

/-- The points of the rooms lie at heights at which the test is defined. -/
theorem columnHeights_of_room (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {t v : ℝ}
    (inside : atHeight sign t v ∈ (T.geometry.room sign j).domain) : v ∈ columnHeights T sign t :=
  ⟨(T.room_ordinary_range inside).1, T.geometry.path_domain sign j inside⟩

/-- The derivatives of the vertical curves of a family have one bound, up to the logarithms of the free inputs.
Source: `04-calculus.tex:46–57,101–109,588–605,825–869`. -/
theorem exists_testColumnCurve (A : ControlledPacketTests F b R ι) {N : ℕ} (jet : N ≤ R.jetOrder)
    (taylor : N ≤ R.taylorOrder) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i sign j t v, atHeight sign t v ∈ ((A.test i).geometry.room sign j).domain → |v| ≤ 1 →
      ∀ (branch : Space (n + k) → Space q) (C : ℝ), 0 ≤ C →
        (∀ l a, a ≤ N - 1 → ‖realJet a (fun s => (branch (packetRealSourcePath (A.test i) s) l : ℂ)) t‖ ≤ C) →
        ColumnCurve F N (K + N * C) A.commonBound (fun l => (A.test i).path.referenceLog (F.freeNode l) t) j
          (stateInput ∘ columnState (A.test i) branch (N - 1) sign t) v := by
  obtain ⟨K₀, K0, control⟩ := A.ordinary_derivative_taylor
  let M := max 1 R.taylorOrder
  let c := max K₀ A.commonBound
  have c0 : 0 ≤ c := K0.trans (le_max_left _ _)
  refine ⟨1 + (K₀ + (M + 1) * c), by have : 0 ≤ (M + 1 : ℝ) * c := by positivity
                                     linarith, fun i sign j t v inside short branch C C0 coefficients => ?_⟩
  let T := A.test i
  let G := T.geometry
  let p := columnState T branch (N - 1) sign t
  have member := columnHeights_of_room T inside
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞) (stateInput ∘ p) v :=
    stateInput_contDiff.contDiffAt.comp v
      ((columnState_smooth T branch (N - 1) sign t).contDiffAt ((columnHeights_open T sign t).mem_nhds member))
  have read (s : ℕ) (slot : Fin ((n + q) + k)) :
      residualCurveJet s (stateInput ∘ p) v slot = realJet s (fun v => stateInput (p v) slot) v :=
    residualCurveJet_apply (smooth.of_le (by exact_mod_cast le_top)) slot
  have past : (G.room sign j).start < t := by simpa only [atHeight_re] using inside.1
  have cut : T.workingAnchor - R.backstep < t := by simpa only [atHeight_re] using T.cut_lt_re_of_mem_room inside
  have extra : 0 ≤ (N : ℝ) * C := by positivity
  have half : 0 ≤ K₀ + (M + 1) * c := by positivity
  refine ⟨fun s low high slot => ?_, fun s low high l kept => ?_⟩
  · rw [read]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) slot
    · -- the ordinary test
      have form : (fun v => stateInput (p v) (Fin.castAdd k (Fin.castAdd q a))) =
          fun v => T.ordinary.value (atHeight sign t v) a := by
        funext v
        simp only [stateInput, ordinaryGraphInput, p, columnState, PacketTest.input, Fin.append_left]
      rw [form, signedOrdinaryPathJet_norm T.ordinary sign t v a s member.1]
      let y := lateralSign sign * v
      have place : atHeight true t y = atHeight sign t v := by
        simp only [atHeight, y, lateralSign]
        cases sign <;> simp
      have line : (fun w => T.ordinary.value (atHeight true t w) a) =
          fun w : ℝ => T.ordinary.value ((t : ℂ) + Complex.I * w) a := by
        funext w
        simp [atHeight, lateralSign]
      have turn := signedOrdinaryPathJet_norm T.ordinary true t y a s (by rw [place]; exact member.1)
      rw [place, line] at turn
      rw [← turn]
      have own : (t : ℂ) + Complex.I * (y : ℂ) ∈ (G.room sign j).domain := by
        have h : (t : ℂ) + Complex.I * (y : ℂ) = atHeight sign t v := by
          simp only [atHeight, y]
          push_cast
          ring
        rw [h]
        exact inside
      have size : |y| ≤ 1 := by rw [abs_mul, abs_lateralSign, one_mul]; exact short
      obtain ⟨jets, compare⟩ := control i sign j a t y own
      have order : s ≤ M := high.trans (taylor.trans (le_max_right _ _))
      have near := compare M s le_rfl low order
      have centre := Hilbert16.FlagPaths.norm_realJet_realTaylor_le M
        (fun x => (T.ordinary.real_reference x a : ℂ)) t s size (C := c) fun h hh => by
          rcases Nat.eq_zero_or_pos h with rfl | pos
          · exact (A.ordinary_jet_bound i a 0 (Nat.zero_le _) t (PacketTest.real_mem_domain T cut) cut.le).trans
              (le_max_right _ _)
          · exact (jets h pos hh).trans (le_max_left _ _)
      have small : K₀ * |y| ^ (M + 1 - s) ≤ K₀ := mul_le_of_le_one_right K0 (pow_le_one₀ (abs_nonneg _) size)
      have total := norm_le_norm_add_norm_sub' (realJet s (fun w : ℝ => T.ordinary.value ((t : ℂ) + Complex.I * w) a) y)
        (realJet s (realTaylor M (fun x => (T.ordinary.real_reference x a : ℂ)) t) y)
      linarith
    · -- the Taylor polynomial of the branch
      have form : (fun v => stateInput (p v) (Fin.castAdd k (Fin.natAdd n a))) =
          fun v => branchTaylor branch T (N - 1) (atHeight sign t v) a := by
        funext v
        simp only [stateInput, ordinaryGraphInput, p, columnState, Fin.append_left, Fin.append_right]
      rw [form]
      have h := branchTaylor_verticalJet_norm_le branch T (N - 1) s sign t a short fun e he => coefficients a e he
      have count : (((N - 1 : ℕ) : ℝ) + 1) = N := by
        have : 1 ≤ N := low.trans high
        exact_mod_cast Nat.sub_add_cancel this
      rw [count] at h
      linarith
  · rw [read]
    have form : (fun v => stateInput (p v) (Fin.natAdd (n + q) l)) =
        fun v => Complex.exp (T.path.freeLog (atHeight sign t v) l) := by
      funext v
      simp only [stateInput, ordinaryGraphInput, p, columnState, PacketTest.input, Fin.append_right]
    rw [form]
    have h := signedFreePathJet_bound G sign j l s kept
      (high.trans (jet.trans ((Nat.le_add_right _ _).trans T.geometry_order))) inside
    have log : 0 ≤ T.path.referenceLog (F.freeNode l) t :=
      (zero_lt_one.trans (G.reference_positive sign j _ t past)).le
    refine h.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (A.geometry_bound i) log)).trans ?_)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)

#print axioms exists_testColumnCurve

end Hilbert16.CleanRoom
