import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorDisks
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ServedExplicitPaths
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Drift and Taylor constants of strip families

The vertical drift of the ordinary values on the rooms and the differentiated Taylor remainders of the ordinary tests
have constants which depend only on the slope bound and the width of the strips and on the orders. The tests with these
data form one family, indexed by all of them, and its constants serve every family with the same data.
Source: `04-calculus.tex:46–57,746–786`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One drift constant serves all families of packet tests whose ordinary domains contain the forward strip, whose
rooms fit the ordinary widths, and whose ordinary derivatives have one bound there.
Source: `04-calculus.tex:49–52,780–783`. -/
theorem exists_ordinaryDriftWith (R : PacketRequest m n k b) (D : ℝ) :
    ∃ C : ℝ, ∀ {ι : Type} (test : ι → PacketTest F n b R),
      (∀ i (z : ℂ), (test i).geometry.commonStart < z.re → (test i).workingAnchor - R.backstep ≤ z.re →
        |z.im| < (test i).ordinary.halfWidth → z ∈ (test i).ordinary.domain) →
      (∀ i (sign : Bool) (j : Fin m) (z : ℂ), z ∈ ((test i).geometry.room sign j).domain →
        |z.im| < (test i).ordinary.halfWidth) →
      (∀ i (z : ℂ), z ∈ (test i).ordinary.domain → (test i).geometry.commonStart < z.re → |z.im| ≤ 1 →
        ‖deriv (test i).ordinary.value z‖ ≤ D) →
      OrdinaryRoomDriftWith test C := by
  let Good : PacketTest F n b R → Prop := fun T =>
    (∀ z : ℂ, T.geometry.commonStart < z.re → T.workingAnchor - R.backstep ≤ z.re →
        |z.im| < T.ordinary.halfWidth → z ∈ T.ordinary.domain) ∧
      (∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain → |z.im| < T.ordinary.halfWidth) ∧
      ∀ z : ℂ, z ∈ T.ordinary.domain → T.geometry.commonStart < z.re → |z.im| ≤ 1 →
        ‖deriv T.ordinary.value z‖ ≤ D
  obtain ⟨C, drift⟩ := OrdinaryRoomDrift.of_strip_deriv (fun T : {T // Good T} => T.1) D
    (fun T => T.2.1) (fun T => T.2.2.1) (fun T => T.2.2.2)
  exact ⟨C, fun test strip width bound i sign j z hz past small =>
    drift ⟨test i, strip i, width i, bound i⟩ sign j z hz past small⟩

/-- One constant serves the differentiated Taylor comparisons of all families of ordinary tests with disks of one
radius along the vertical columns of their rooms and one bound of the derivatives on them.
Source: `04-calculus.tex:46–57,110–127,746–784`. -/
theorem exists_ordinaryTaylorWith {N : ℕ} (M : ℕ) {ρ B : ℝ} (radius : 0 < ρ) (nonnegative : 0 ≤ B) :
    ∃ K : ℝ, ∀ {ι : Type} (ordinary : ι → OrdinaryTest n b N) (room : ι → Bool → Fin m → Set ℂ),
      (∀ i sign band (u v : ℝ), (u : ℂ) + Complex.I * v ∈ room i sign band →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall ((u : ℂ) + (t : ℂ) * (Complex.I * v)) ρ,
          w ∈ (ordinary i).domain ∧ ‖deriv (ordinary i).value w‖ ≤ B) →
      OrdinaryDerivativeTaylorWith ordinary room M K := by
  let Good : OrdinaryTest n b N × (Bool → Fin m → Set ℂ) → Prop := fun p =>
    ∀ sign band (u v : ℝ), (u : ℂ) + Complex.I * v ∈ p.2 sign band →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall ((u : ℂ) + (t : ℂ) * (Complex.I * v)) ρ,
        w ∈ p.1.domain ∧ ‖deriv p.1.value w‖ ≤ B
  obtain ⟨K, positive, taylor⟩ := OrdinaryDerivativeTaylor.of_derivativeDisks
    (fun p : {p // Good p} => p.1.1) (fun p => p.1.2) M radius nonnegative (fun p => p.2)
  exact ⟨K, fun ordinary room disks =>
    ⟨positive, fun i sign band j u v here => taylor ⟨(ordinary i, room i), disks i⟩ sign band j u v here⟩⟩

/-- One drift constant serves all packet tests over strip tests with one slope bound whose rooms lie in half the
strip. Source: `04-calculus.tex:49–52,780–783`. -/
theorem exists_stripDriftWith (R : PacketRequest m n k b) (B : ℝ) :
    ∃ C : ℝ, ∀ {ι : Type} (O : StripTests n b ι) (T : ι → PacketTest F n b R),
      (∀ i, (T i).ordinary = O.test R.jetOrder i) →
      (∀ i sign j z, z ∈ ((T i).geometry.room sign j).domain → |z.im| < O.width / 2) → O.bound ≤ B →
      OrdinaryRoomDriftWith T C := by
  obtain ⟨C, drift⟩ := exists_ordinaryDriftWith (F := F) R B
  refine ⟨C, fun O T ordinary width bound => drift T (fun i z _ _ h => ?_) (fun i sign j z hz => ?_)
    (fun i z hz _ _ => ?_)⟩
  · rw [ordinary, O.test_width] at h
    rw [ordinary, O.test_domain]
    exact h
  · rw [ordinary, O.test_width]
    linarith [width i sign j z hz, O.width_positive]
  · rw [ordinary, O.test_domain] at hz
    rw [ordinary, O.test_value]
    exact (O.slope_bound i z hz).trans bound

/-- One Taylor constant serves all packet tests over strip tests of one width with one slope bound whose rooms lie in
half the strip. Source: `04-calculus.tex:46–57,110–127,746–786`. -/
theorem exists_stripTaylorWith (R : PacketRequest m n k b) (M : ℕ) (w B : ℝ) :
    ∃ K : ℝ, ∀ {ι : Type} (O : StripTests n b ι) (T : ι → PacketTest F n b R),
      (∀ i, (T i).ordinary = O.test R.jetOrder i) →
      (∀ i sign j z, z ∈ ((T i).geometry.room sign j).domain → |z.im| < O.width / 2) → O.width = w →
      O.bound ≤ B →
      OrdinaryDerivativeTaylorWith (fun i => (T i).ordinary) (fun i sign j => ((T i).geometry.room sign j).domain)
        M K := by
  by_cases positive : 0 < w
  · obtain ⟨K, taylor⟩ := exists_ordinaryTaylorWith (n := n) (b := b) (N := R.jetOrder) (m := m) M
      (div_pos positive four_pos) (le_max_right B 0)
    refine ⟨K, fun O T ordinary width wide bound => taylor (fun i => (T i).ordinary)
      (fun i sign j => ((T i).geometry.room sign j).domain) fun i sign j u v hit t ht z hz => ?_⟩
    have height : |v| < O.width / 2 := by simpa using width i sign j _ hit
    have center : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
    have close := (Complex.abs_im_le_norm (z - ((u : ℂ) + (t : ℂ) * (Complex.I * v)))).trans
      (by simpa only [mem_closedBall, dist_eq_norm] using hz)
    rw [Complex.sub_im, center] at close
    have small : |t * v| ≤ |v| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have difference := abs_sub_abs_le_abs_sub z.im (t * v)
    have strip : z ∈ interpolationStrip O.width := by
      change |z.im| < O.width
      linarith only [height, close, small, difference, O.width_positive, wide]
    show z ∈ (T i).ordinary.domain ∧ ‖deriv (T i).ordinary.value z‖ ≤ max B 0
    rw [ordinary, O.test_domain, O.test_value]
    exact ⟨strip, (O.slope_bound i z strip).trans (bound.trans (le_max_left _ _))⟩
  · exact ⟨0, fun O _ _ _ wide _ => absurd (show 0 < w by rw [← wide]; exact O.width_positive) positive⟩

/-- The common jet bound of strip tests with given bounds is at most that of the bounds. -/
theorem StripTests.HasBounds.totalBound_le {ι : Type} {O : StripTests n b ι} {c : JointGrowth.StripBounds}
    (h : O.HasBounds c) (N : ℕ) : O.totalBound N ≤ 1 + ∑ r ∈ Finset.range (N + 1), c.jets r := by
  unfold StripTests.totalBound
  gcongr with r
  exact h.2.2 r

/-- Tests with the free references of other tests, whose forward ranges begin no earlier, meet their cap comparisons from
the same start at each accuracy. Source: `02-flags.tex:305–322`. -/
theorem capControlWith_of_free {ι : Type} {R : PacketRequest m n k b} {n' : ℕ} {b' : Space n'}
    {R' : PacketRequest m n' k b'} {κ : Type} {A : κ → PacketTest F n' b' R'} {U : ℝ → ℝ}
    (h : FamilyCapControlWith A U) (T : ι → PacketTest F n b R) (index : ι → κ)
    (free : ∀ i l, (T i).path.referenceLog (F.freeNode l) = (A (index i)).path.referenceLog (F.freeNode l))
    (cut : ∀ i, (A (index i)).workingAnchor - R'.backstep ≤ (T i).workingAnchor - R.backstep) :
    FamilyCapControlWith T U := by
  intro d e c next order child run ε positive i u after ready
  have paid := h d e c next order child run ε positive (index i) u after ((cut i).trans ready)
  obtain ⟨l, rfl⟩ := run e le_rfl order.le
  obtain ⟨r, rfl⟩ := run c order.le le_rfl
  have logE := free i l
  have logC := free i r
  have rateE : (T i).path.rate (F.freeNode l) u = (A (index i)).path.rate (F.freeNode l) u :=
    congrArg (fun f : ℝ → ℝ => deriv f u) logE
  have rateC : (T i).path.rate (F.freeNode r) u = (A (index i)).path.rate (F.freeNode r) u :=
    congrArg (fun f : ℝ → ℝ => deriv f u) logC
  rw [logE, logC, rateE, rateC]
  exact paid

/-- The sum of the moduli of the orders up to a bound. -/
def sumModulus (μ : ℕ → VanishingModulus) (N : ℕ) : VanishingModulus where
  value u := ∑ a ∈ Finset.range (N + 1), (μ a).value u
  nonnegative u := Finset.sum_nonneg fun a _ => (μ a).nonnegative u
  tends_zero := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (Finset.range (N + 1)) fun a _ => (μ a).tends_zero

theorem le_sumModulus (μ : ℕ → VanishingModulus) {N a : ℕ} (le : a ≤ N) (u : ℝ) :
    (μ a).value u ≤ (sumModulus μ N).value u :=
  Finset.single_le_sum (f := fun a => (μ a).value u) (fun a _ => (μ a).nonnegative u)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le le))

/-- One modulus for the orders from one to a bound, from the moduli of strip tests slow after their starts. -/
theorem StripTests.SlowAfter.upTo {ι : Type} {O : StripTests n b ι} {start : ι → ℝ} (h : O.SlowAfter start) (N : ℕ) :
    ∃ μ : VanishingModulus, ∀ a, 0 < a → a ≤ N → ∀ i j (u : ℝ), start i ≤ u →
      ‖realJet a (fun v => (O.reference i v j : ℂ)) u‖ ≤ μ.value u := by
  classical
  choose small bound using fun a : ℕ => h (a + 1) a.succ_pos
  refine ⟨sumModulus small N, fun a positive le i j u past => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  exact (bound c i j u past).trans (le_sumModulus small (by omega) u)

/-- A served family whose trials are slow after starts at most the trial starts is slow on its whole forward range.
Source: `04-calculus.tex:46–57,660–664,735–760`. -/
theorem FrameServing.slowForward {Tag : Type} {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
    {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {κ : Type}
    {A : ControlledPacketTests F b₁ R₁ κ} {X : FrameTrials C near order A} (S : FrameServing C mark power W X)
    {start : κ → ℝ} (slow : X.tests.SlowAfter start) (le : ∀ i, start i ≤ X.start i) : SlowForward S.actual := by
  obtain ⟨μ, bound⟩ := slow.upTo W.taylorOrder
  refine ⟨μ, fun i j a positive high u late => ?_⟩
  have reference : (S.actual.test i).ordinary.real_reference = X.tests.reference i := by
    rw [S.ordinary i, X.tests.test_reference]
  rw [reference]
  refine bound a positive high i j u ((le i).trans ((S.started i).trans ?_))
  rw [(S.actual.test i).geometry_backstep]
  exact late

/-- A served family over an explicit reference family is explicit from its working starts, when the served paths start
no later. Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:795–855`. -/
theorem FrameServing.explicitAll {Tag : Type} {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
    {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {κ : Type}
    {A : ControlledPacketTests F b₁ R₁ κ} {X : FrameTrials C near order A} (S : FrameServing C mark power W X)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (start : ∀ i, (S.actual.test i).path.start ≤ (A.test i).path.start) :
    ∀ i, ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - W.backstep) := by
  intro i
  refine S.explicit (explicit i) (start i) (A.test i).path_backstep ?_
  rw [← (S.actual.test i).geometry_backstep]
  exact (X.start_after i).trans (S.started i)

#print axioms capControlWith_of_free
#print axioms le_sumModulus
#print axioms StripTests.SlowAfter.upTo
#print axioms FrameServing.slowForward
#print axioms FrameServing.explicitAll
#print axioms exists_ordinaryDriftWith
#print axioms exists_ordinaryTaylorWith
#print axioms exists_stripDriftWith
#print axioms exists_stripTaylorWith
#print axioms StripTests.HasBounds.totalBound_le

end Hilbert16.CleanRoom
