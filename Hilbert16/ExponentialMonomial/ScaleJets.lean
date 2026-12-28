import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoordinateJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Jets of the current scales on a common room

On a common room a free scale is its independent coordinate, and a dependent
scale is `exp (∑_{l > i} a_{il} Z_l + b_i)` by the triangular flag equations.
Descending through the nodes, the jets of every scale along the sublists of a
word are bounded by a power of `κ · B · M`, where `B` bounds the background
jets, `M` bounds the scale values and `κ` depends only on the word length and
the flag coefficients.
Source: 04-calculus.tex:101–109,356–367.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}

/-- The constant of the scale jet bound: the factorial count of the
exponential and the binary Leibniz counts times the flag coefficients. -/
def scaleJetConst (F : FlagSignature m k) (N : ℕ) : ℝ :=
  (N.factorial : ℝ) + 2 ^ N * (1 + ∑ i, ∑ l, |F.coefficient i l|)

theorem one_le_scaleJetConst (F : FlagSignature m k) (N : ℕ) : 1 ≤ scaleJetConst F N := by
  unfold scaleJetConst
  have h1 : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have h2 : 0 ≤ (2 : ℝ) ^ N * (1 + ∑ i, ∑ l, |F.coefficient i l|) := by positivity
  linarith

/-- Jet bounds transfer along functions equal near the point. -/
theorem SubJetBound.congr_nhds {d : ℕ} {f g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {w : List (ComplexDerivativeSlot d)} {B : ℝ} (h : f =ᶠ[𝓝 x] g)
    (hf : SubJetBound f x w B) : SubJetBound g x w B := by
  intro v hv
  rw [← (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq h v).self_of_nhds]
  exact hf v hv

/-- Finite sums. -/
theorem subJetBound_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)} {A : ι → ℝ}
    (hA : ∀ i ∈ s, SubJetBound (f i) x w (A i)) :
    SubJetBound (fun y => ∑ i ∈ s, f i y) x w (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using subJetBound_const (0 : ℂ) x w
  | insert a s ha ih =>
    have hsum : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ i ∈ s, f i y) U :=
      ContDiffOn.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h := subJetBound_add hU (hf a (Finset.mem_insert_self a s)) hsum hx
      (hA a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hA i (Finset.mem_insert_of_mem hi)))
    simpa only [Finset.sum_insert ha] using h

private theorem pow_mono_one {Λ : ℝ} (hΛ : 1 ≤ Λ) {a b : ℕ} (h : a ≤ b) : Λ ^ a ≤ Λ ^ b :=
  pow_le_pow_right₀ hΛ h

/-- Jets of the current scales from a node `i₀` on, on a common room, along the
sublists of a word, from background jet bounds `B` and value bounds `M` of the
scales from `i₀` on (the flag is triangular: a scale depends only on later
scales). -/
theorem currentRoom_scale_subJetBound (R : CurrentRoom C sign band)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) (w : List (ComplexDerivativeSlot (n + k)))
    {B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (i₀ : Fin m)
    (hbg : ∀ i, i₀ ≤ i →
      SubJetBound (fun y => (C.background sign band i).value (R.background i) y) x w B)
    (hval : ∀ i, i₀ ≤ i → ‖R.scaleValue i x‖ ≤ M) (i : Fin m) (hi₀ : i₀ ≤ i) :
    SubJetBound (R.scaleValue i) x w
      ((scaleJetConst F w.length * B * M) ^ ((2 * (w.length + 1)) ^ (m - i.val))) := by
  set Λ := scaleJetConst F w.length * B * M with hΛdef
  have hκ := one_le_scaleJetConst F w.length
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ scaleJetConst F w.length * B := one_le_mul_of_one_le_of_one_le hκ hB
    exact one_le_mul_of_one_le_of_one_le this hM
  have hMΛ : M ≤ Λ := by
    have : 1 ≤ scaleJetConst F w.length * B := one_le_mul_of_one_le_of_one_le hκ hB
    calc M = 1 * M := (one_mul M).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  set q := 2 * (w.length + 1) with hq
  have hq1 : 1 ≤ q := by omega
  -- strong induction on the distance to the last node
  suffices H : ∀ N : ℕ, ∀ i : Fin m, i₀ ≤ i → m - i.val ≤ N →
      SubJetBound (R.scaleValue i) x w (Λ ^ (q ^ (m - i.val))) from H _ i hi₀ le_rfl
  intro N
  induction N with
  | zero =>
    intro i _ hi
    have := i.isLt
    omega
  | succ N ih =>
    intro i hi₀ hi
    by_cases hfree : i ∈ Set.range F.freeNode
    · obtain ⟨l, rfl⟩ := hfree
      have hcoord := subJetBound_coord (Fin.natAdd n l) x w
      have hxv : x (Fin.natAdd n l) = R.scaleValue (F.freeNode l) x :=
        (R.free_scale l x hx).symm
      have hmax : max ‖x (Fin.natAdd n l)‖ 1 ≤ Λ ^ (q ^ (m - (F.freeNode l).val)) := by
        refine max_le ?_ (one_le_pow₀ hΛ1)
        rw [hxv]
        refine (hval _ hi₀).trans (hMΛ.trans ?_)
        calc Λ = Λ ^ 1 := (pow_one Λ).symm
          _ ≤ _ := pow_mono_one hΛ1 (Nat.one_le_pow _ _ (by omega))
      exact (hcoord.mono hmax).congr_nhds ((R.free_scale_germ l x hx).symm)
    · -- dependent node: Z_i = exp (∑_{l > i} a_il Z_l + b_i)
      set E' := q ^ (m - i.val - 1) with hE'
      have hE'1 : 1 ≤ E' := Nat.one_le_pow _ _ (by omega)
      have hlater : ∀ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
          SubJetBound (R.scaleValue l) x w (Λ ^ E') := by
        intro l hl
        have hil : i < l := (Finset.mem_filter.mp hl).2
        have hlt : m - l.val ≤ N := by have := l.isLt; omega
        refine (ih l (hi₀.trans hil.le) hlt).mono (pow_mono_one hΛ1 (Nat.pow_le_pow_right (by omega) ?_))
        omega
      let h : ComplexSpace (n + k) → ℂ := fun y =>
        (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
          (F.coefficient i l : ℂ) * R.scaleValue l y) +
          (C.background sign band i).value (R.background i) y
      have hbgsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => (C.background sign band i).value (R.background i) y) R.domain :=
        ((C.background sign band i).smooth (R.background i)).mono
          (fun y hy => ((R.mem_domain y).mp hy).2 i)
      have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) h R.domain :=
        (ContDiffOn.sum fun l _ => contDiffOn_const.mul (R.scale_smooth l)).add hbgsmooth
      have hsumB : SubJetBound
          (fun y => ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
            (F.coefficient i l : ℂ) * R.scaleValue l y) x w
          (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
            (2 : ℝ) ^ w.length * ‖(F.coefficient i l : ℂ)‖ * Λ ^ E') :=
        subJetBound_finset_sum _ R.domain_open
          (fun l _ => contDiffOn_const.mul (R.scale_smooth l)) hx
          (fun l hl => subJetBound_const_mul R.domain_open (R.scale_smooth l) hx _ (hlater l hl))
      set A := (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
            (2 : ℝ) ^ w.length * ‖(F.coefficient i l : ℂ)‖ * Λ ^ E') + B with hAdef
      have hhB : SubJetBound h x w A :=
        subJetBound_add R.domain_open
          (ContDiffOn.sum fun l _ => contDiffOn_const.mul (R.scale_smooth l)) hbgsmooth hx
          hsumB (hbg i hi₀)
      have hΛE : 1 ≤ Λ ^ E' := one_le_pow₀ hΛ1
      have hcoef : ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), ‖(F.coefficient i l : ℂ)‖ ≤
          ∑ i, ∑ l, |F.coefficient i l| := by
        calc _ ≤ ∑ l, ‖(F.coefficient i l : ℂ)‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => norm_nonneg _)
          _ = ∑ l, |F.coefficient i l| := by simp [Complex.norm_real]
          _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ l, |F.coefficient i l|)
              (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hA1 : 1 ≤ A := by
        have : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
            (2 : ℝ) ^ w.length * ‖(F.coefficient i l : ℂ)‖ * Λ ^ E' :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hAΛ : A ≤ Λ ^ (E' + 1) := by
        have hsum_le : (∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l),
            (2 : ℝ) ^ w.length * ‖(F.coefficient i l : ℂ)‖ * Λ ^ E') ≤
            (2 : ℝ) ^ w.length * (∑ i, ∑ l, |F.coefficient i l|) * Λ ^ E' := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoef (by positivity)) (by linarith)
        have hκ2 : (2 : ℝ) ^ w.length * (1 + ∑ i, ∑ l, |F.coefficient i l|) ≤
            scaleJetConst F w.length := by
          unfold scaleJetConst
          have : (0 : ℝ) ≤ (w.length.factorial : ℝ) := Nat.cast_nonneg _
          linarith
        have hsumc : 0 ≤ ∑ i, ∑ l, |F.coefficient i l| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h2pos : (0 : ℝ) < 2 ^ w.length := by positivity
        calc A ≤ (2 : ℝ) ^ w.length * (∑ i, ∑ l, |F.coefficient i l|) * Λ ^ E' + B := by
              rw [hAdef]; linarith
          _ ≤ (2 : ℝ) ^ w.length * (1 + ∑ i, ∑ l, |F.coefficient i l|) * B * Λ ^ E' := by
              have hc1 : (1 : ℝ) ≤ 2 ^ w.length := one_le_pow₀ (by norm_num)
              have hB0 : 0 ≤ B := by linarith
              have h1 := le_mul_of_one_le_right
                (by positivity : 0 ≤ (2 : ℝ) ^ w.length * (∑ i, ∑ l, |F.coefficient i l|) * Λ ^ E') hB
              have h2 : (1 * B) * 1 ≤ ((2 : ℝ) ^ w.length * B) * Λ ^ E' :=
                mul_le_mul (mul_le_mul_of_nonneg_right hc1 hB0) hΛE (by norm_num) (by positivity)
              have h3 : (2 : ℝ) ^ w.length * (1 + ∑ i, ∑ l, |F.coefficient i l|) * B * Λ ^ E' =
                  (2 : ℝ) ^ w.length * B * Λ ^ E' +
                    (2 : ℝ) ^ w.length * (∑ i, ∑ l, |F.coefficient i l|) * Λ ^ E' * B := by ring
              rw [h3]
              linarith
          _ ≤ scaleJetConst F w.length * B * Λ ^ E' := by
              have hB0 : 0 ≤ B := by linarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ2 hB0) (by linarith)
          _ ≤ Λ * Λ ^ E' := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              calc scaleJetConst F w.length * B = scaleJetConst F w.length * B * 1 := (mul_one _).symm
                _ ≤ Λ := mul_le_mul_of_nonneg_left hM (by nlinarith)
          _ = Λ ^ (E' + 1) := by ring
      have hexp := subJetBound_exp R.domain_open hsmooth hx hA1 hhB
      -- the dependent scale equals exp h near x
      have heq : (fun y => Complex.exp (h y)) =ᶠ[𝓝 x] R.scaleValue i := by
        filter_upwards [R.domain_open.mem_nhds hx] with y hy
        have hflag := (R.flag_equations y hy).2 i hfree
        change Complex.exp (h y) = Complex.exp _
        congr 1
        rw [hflag]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m => i < l)]
        have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin m => ¬ i < l),
            (F.coefficient i l : ℂ) * Complex.exp ((C.logarithm sign band l).value (R.logarithm l) y) = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hle : l ≤ i := not_lt.mp (Finset.mem_filter.mp hl).2
            rw [F.triangular i l hle]
            simp
        rw [hzero, add_zero]
        rfl
      have hhx : Complex.exp (h x) = R.scaleValue i x := heq.self_of_nhds
      have hval' : ‖Complex.exp (h x)‖ ≤ M := hhx ▸ hval i hi₀
      refine (hexp.mono ?_).congr_nhds heq
      -- numeric bound
      have hfac : (w.length.factorial : ℝ) ≤ scaleJetConst F w.length := by
        unfold scaleJetConst; have : (0 : ℝ) ≤ 2 ^ w.length * (1 + ∑ i, ∑ l, |F.coefficient i l|) := by
          have : 0 ≤ ∑ i, ∑ l, |F.coefficient i l| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          positivity
        linarith
      have hfacM : (w.length.factorial : ℝ) * M ≤ Λ := by
        calc (w.length.factorial : ℝ) * M ≤ scaleJetConst F w.length * M :=
              mul_le_mul_of_nonneg_right hfac (by linarith)
          _ ≤ Λ := by
              rw [hΛdef]
              calc scaleJetConst F w.length * M = scaleJetConst F w.length * 1 * M := by ring
                _ ≤ scaleJetConst F w.length * B * M :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by linarith)) (by linarith)
      have hpowA : A ^ w.length ≤ (Λ ^ (E' + 1)) ^ w.length :=
        pow_le_pow_left₀ (by linarith) hAΛ _
      have hexpo : (E' + 1) * w.length + 1 ≤ q ^ (m - i.val) := by
        have hpow : q ^ (m - i.val) = q * E' := by
          rw [hE', ← pow_succ']
          congr 1
          have := i.isLt
          omega
        rw [hpow, hq]
        nlinarith
      calc (w.length.factorial : ℝ) * A ^ w.length * ‖Complex.exp (h x)‖
          = A ^ w.length * ((w.length.factorial : ℝ) * ‖Complex.exp (h x)‖) := by ring
        _ ≤ (Λ ^ (E' + 1)) ^ w.length * Λ := by
            refine mul_le_mul hpowA ?_ (by positivity) (by positivity)
            exact (mul_le_mul_of_nonneg_left hval' (Nat.cast_nonneg _)).trans hfacM
        _ = Λ ^ ((E' + 1) * w.length + 1) := by rw [← pow_mul, pow_succ]
        _ ≤ Λ ^ (q ^ (m - i.val)) := pow_mono_one hΛ1 hexpo

#print axioms currentRoom_scale_subJetBound

end Hilbert16.ExponentialMonomial
