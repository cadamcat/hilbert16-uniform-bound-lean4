import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AnalyticDefs
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Localize
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.ReducedOnNN
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
import Hilbert16.SetCells.Reduced.WritingTools
/-!
# The evaluation map and claims of Proposition 2

The evaluation map `z ↦ (φ(x), y)`, the claims C_d, sign-defined box preimages,
and reduced base functions agreeing with analytic functions of the base functions.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The evaluation map of Proposition 2: bounded base functions and the
last coordinate. -/
noncomputable def prop2Args {N : ℕ} (φ : Fin N → Space n → ℝ) (z : Space (n + 1)) :
    Space (N + 1) :=
  Fin.snoc (fun i => φ i (Fin.init z)) (z (Fin.last n))

/-- Claim C_d: functions general of order at most `d` on the compact image
compose to reduced functions, at any number of base variables.
Source: refs/lion-rolin-1997-aif-1583.txt:620–626 (affirmations C_d). -/
def Prop2Claim (n d : ℕ) : Prop :=
  ∀ (N' : ℕ) {C : Set (Space (n + 1))} (_hC : RSet (R (n + 1)) C)
    {φ : Fin N' → Space n → ℝ} (_hφ : ∀ i, R n (φ i))
    (_hbdd : Bornology.IsBounded (prop2Args φ '' C))
    {F : Space (N' + 1) → ℝ} {O : Set (Space (N' + 1))} (_hO : IsOpen O)
    (_hF : AnalyticOnNhd ℝ F O) (_hcl : closure (prop2Args φ '' C) ⊆ O)
    (_hgen : ∀ w ∈ closure (prop2Args φ '' C), yGeneralLE F w d),
    ReducedOnNN C (fun z => F (prop2Args φ z))

theorem snocBox_image {N : ℕ} (A' : Set (Space N)) (I : Set ℝ) :
    snocBox '' (A' ×ˢ I) = {v : Space (N + 1) | Fin.init v ∈ A' ∧ v (Fin.last N) ∈ I} := by
  ext v
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    simp [snocBox, hx, ht]
  · rintro ⟨hx, ht⟩
    exact ⟨(Fin.init v, v (Fin.last N)), ⟨hx, ht⟩, Fin.snoc_init_self v⟩

theorem isOpen_snocBox {N : ℕ} {A' : Set (Space N)} {I : Set ℝ} (hA' : IsOpen A')
    (hI : IsOpen I) : IsOpen (snocBox '' (A' ×ˢ I)) := by
  rw [snocBox_image]
  exact (hA'.preimage (continuous_pi fun i => continuous_apply _)).inter
    (hI.preimage (continuous_apply _))

/-- Preimages of closed boxes under the evaluation map are sign-defined: the
base part is a base box, the last coordinate an interval cut.
Source: refs/lion-rolin-1997-aif-1583.txt:325–335 (propriété 3). -/
theorem rset_prop2_box (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i)) (l r : Fin (N + 1) → ℝ) :
    RSet (R (n + 1)) (C ∩ prop2Args φ ⁻¹' cBox l r) := by
  have hbase : RSet (R n) {x : Space n | ∀ i : Fin N,
      l (Fin.castSucc i) ≤ φ i x ∧ φ i x ≤ r (Fin.castSucc i)} := by
    refine (RSet.iInter (fun i => (RSet.le hB (hB.const (l (Fin.castSucc i))) (hφ i)).inter
      (RSet.le hB (hφ i) (hB.const (r (Fin.castSucc i)))))).congr ?_
    ext x
    simp [mem_iInter]
  have hlo : RSet (R (n + 1)) {z : Space (n + 1) | l (Fin.last N) ≤ z (Fin.last n)} :=
    (rset_succ_last_lt hB (hB.const (l (Fin.last N)))).compl.congr (by ext; simp)
  have hhi : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) ≤ r (Fin.last N)} :=
    (rset_succ_lt_last hB (hB.const (r (Fin.last N)))).compl.congr (by ext; simp)
  refine (hC.inter ((rset_succ_base hB hbase).inter (hlo.inter hhi))).congr ?_
  ext z
  simp only [mem_inter_iff, mem_preimage, cBox, mem_setOf_eq, prop2Args]
  constructor
  · rintro ⟨hz, hb, h1, h2⟩
    refine ⟨hz, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]; exact ⟨h1, h2⟩
    · simp only [Fin.snoc_castSucc]; exact hb i
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun i => by simpa using h (Fin.castSucc i), by simpa using (h (Fin.last N)).1,
      by simpa using (h (Fin.last N)).2⟩

/-- An analytic function of bounded reduced base functions, analytic near the
base parts of the closure of the image, agrees on the set with a reduced function
of the base (claim `A` after modifying the base functions off the projection). -/
theorem exists_R_comp_on (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    (hbdd : Bornology.IsBounded (prop2Args φ '' C))
    {G : Space N → ℝ} {A' : Set (Space N)} (hA'o : IsOpen A') (hG : AnalyticOnNhd ℝ G A')
    (hsub : ∀ w ∈ closure (prop2Args φ '' C), Fin.init w ∈ A') :
    ∃ g : Space n → ℝ, R n g ∧ ∀ z ∈ C, g (Fin.init z) = G (fun j => φ j (Fin.init z)) := by
  classical
  rcases C.eq_empty_or_nonempty with hCe | ⟨z₀, hz₀⟩
  · exact ⟨fun _ => 0, hB.const 0, fun z hz => by rw [hCe] at hz; exact absurd hz (notMem_empty z)⟩
  let B₀ : Set (Space n) := {x | ∃ t, (Fin.snoc x t : Space (n + 1)) ∈ C}
  have hB₀ : RSet (R n) B₀ := rset_proj hB hC
  let φ' : Fin N → Space n → ℝ := fun i x => if x ∈ B₀ then φ i x else φ i (Fin.init z₀)
  have hφ' (i : Fin N) : R n (φ' i) := hB.ite hB₀ (hφ i) (hB.const _)
  have hinit : Continuous (fun w : Space (N + 1) => (Fin.init w : Space N)) :=
    continuous_pi fun i => continuous_apply _
  have hrange : range (fun x i => φ' i x) ⊆ (fun w : Space (N + 1) => (Fin.init w : Space N)) ''
      (prop2Args φ '' C) := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ B₀
    · obtain ⟨t, ht⟩ := hx
      refine ⟨prop2Args φ (Fin.snoc x t), mem_image_of_mem _ ht, ?_⟩
      funext i
      have hx' : x ∈ B₀ := ⟨t, ht⟩
      simp [prop2Args, φ', hx', Fin.init]
    · refine ⟨prop2Args φ z₀, mem_image_of_mem _ hz₀, ?_⟩
      funext i
      simp [prop2Args, φ', hx, Fin.init]
  have hbdd' : Bornology.IsBounded ((fun w : Space (N + 1) => (Fin.init w : Space N)) ''
      (prop2Args φ '' C)) := by
    have hK : IsCompact (closure (prop2Args φ '' C)) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    exact (hK.image hinit).isBounded.subset (image_mono subset_closure)
  have hcl' : closure (range fun x i => φ' i x) ⊆ A' := by
    refine (closure_mono hrange).trans ((closure_image_subset_of_bounded hbdd hinit).trans ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hsub w hw
  refine ⟨fun x => G (fun i => φ' i x), hA N φ' hφ' (hbdd'.subset hrange) G A' hA'o hcl' hG,
    fun z hz => ?_⟩
  have hx : Fin.init z ∈ B₀ := ⟨z (Fin.last n), by rw [Fin.snoc_init_self]; exact hz⟩
  simp [φ', hx]

end Hilbert16.SetCells.Reduced
