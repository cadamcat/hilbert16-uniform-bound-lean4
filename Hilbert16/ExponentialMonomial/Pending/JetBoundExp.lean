import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormLength
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.PacketCalculus.OutputEstimates
namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {d : ℕ}

private theorem expJetSplit_length (s : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) :
    (expJetSplit s us).length = us.length := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [expJetSplit, ih]

private theorem expJetSplit_piece_length (s : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) :
    ∀ vs ∈ expJetSplit s us, vs.length = us.length := by
  induction us with
  | nil =>
    intro vs hvs
    simp [expJetSplit] at hvs
  | cons u us ih =>
    intro vs hvs
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    rcases hvs with hhead | ⟨rest, hrest, heq⟩
    · subst vs
      simp
    · subst vs
      have hlen := ih rest hrest
      simp only [List.length_cons]
      omega

private theorem expJetForm_coeff_one_local :
    ∀ (w : List (ComplexDerivativeSlot d)) (p : ℂ × List (List (ComplexDerivativeSlot d))),
      p ∈ expJetForm w → p.1 = 1 := by
  intro w
  induction w with
  | nil =>
    intro p hp
    simp only [expJetForm, List.mem_singleton] at hp
    simpa [hp]
  | cons s w ih =>
    intro p hp
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨q, hq, hp⟩ := hp
    rcases q with ⟨c, us⟩
    have hc : c = 1 := ih (c, us) hq
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨vs, hvs, rfl⟩ | hp
    · simp [hc]
    · rcases hp with heq
      subst p
      simp [hc]

private theorem expJetForm_piece_count_local :
    ∀ (w : List (ComplexDerivativeSlot d))
      (p : ℂ × List (List (ComplexDerivativeSlot d))),
      p ∈ expJetForm w → p.2.length ≤ w.length := by
  intro w
  induction w with
  | nil =>
    intro p hp
    simp only [expJetForm, List.mem_singleton] at hp
    subst p
    simp
  | cons s w ih =>
    intro p hp
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨q, hq, hp⟩ := hp
    rcases q with ⟨c, us⟩
    have hus : us.length ≤ w.length := ih (c, us) hq
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨vs, hvs, rfl⟩ | hp
    · have hlen := expJetSplit_piece_length s us vs hvs
      simp only [Prod.snd, List.length_cons]
      omega
    · rcases hp with heq
      subst p
      simp only [Prod.snd, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem list_sum_map_const {α β : Type*} [Semiring β] (l : List α) (c : β) :
    (l.map fun _ => c).sum = (l.length : β) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    rw [ih]
    rw [add_mul, one_mul]
    ac_rfl

private theorem list_sum_le_sum_map_nat {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem expJetForm_length_le_factorial_local :
    ∀ w : List (ComplexDerivativeSlot d),
      (expJetForm w).length ≤ w.length.factorial := by
  intro w
  induction w with
  | nil => simp [expJetForm]
  | cons s w ih =>
    have hflat :
        (expJetForm (s :: w)).length =
          ((expJetForm w).map fun p => p.2.length + 1).sum := by
      simp [expJetForm, expJetSplit_length]
    have hterm : ∀ p ∈ expJetForm w, p.2.length + 1 ≤ w.length + 1 := by
      intro p hp
      have hp' := expJetForm_piece_count_local w p hp
      omega
    have hsum := list_sum_le_sum_map_nat (expJetForm w)
      (fun p => p.2.length + 1) (fun _ => w.length + 1) hterm
    rw [hflat]
    calc
      ((expJetForm w).map fun p => p.2.length + 1).sum
          ≤ ((expJetForm w).map fun _ => w.length + 1).sum := hsum
      _ = (w.length + 1) * (expJetForm w).length := by
        rw [list_sum_map_const]
        exact Nat.mul_comm _ _
      _ ≤ (w.length + 1) * w.length.factorial := Nat.mul_le_mul_left _ ih
      _ = (w.length + 1).factorial := by rw [Nat.factorial_succ]
      _ = (s :: w).length.factorial := by simp

private theorem list_prod_le_pow_of_bound (l : List ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ a ∈ l, 0 ≤ a) (hl : ∀ a ∈ l, a ≤ A) : l.prod ≤ A ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ b ∈ l, b ≤ A := fun b hb => hl b (by simp [hb])
    have hprod_nonneg : 0 ≤ l.prod := List.prod_nonneg fun b hb => h0 b (by simp [hb])
    calc
      (a :: l).prod = a * l.prod := by simp
      _ ≤ A * (A ^ l.length) := by
        exact mul_le_mul ha (ih (fun b hb => h0 b (by simp [hb])) hl') hprod_nonneg hA
      _ = A ^ (a :: l).length := by simp [pow_succ, mul_comm]

private theorem norm_list_prod_le_local {α : Type*} (l : List α) (f : α → ℂ) :
    ‖(l.map f).prod‖ ≤ (l.map fun a => ‖f a‖).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

private theorem jet_contDiffAt_local (F : ComplexSpace d → ℂ)
    (w : List (ComplexDerivativeSlot d)) (y : ComplexSpace d)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => complexIndependentJet w F x) y := by
  induction w with
  | nil => exact hF
  | cons slot rest ih =>
    obtain ⟨j, imag⟩ := slot
    have hbundled :
        ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fun x => complexIndependentJet rest F x)) y :=
      ih.fderiv_right (by simp)
    have happ := hbundled.clm_apply
      (contDiffAt_const (c := Pi.single j (if imag then Complex.I else (1 : ℂ))))
    simpa only [complexIndependentJet] using happ

private theorem jet_differentiableAt_local (F : ComplexSpace d → ℂ)
    (w : List (ComplexDerivativeSlot d)) (s : Set (ComplexSpace d))
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F s) (hs : IsOpen s)
    (y : ComplexSpace d) (hy : y ∈ s) :
    DifferentiableAt ℝ (fun x => complexIndependentJet w F x) y := by
  have hAt : ContDiffAt ℝ (⊤ : ℕ∞) F y := hF.contDiffAt (hs.mem_nhds hy)
  exact (jet_contDiffAt_local F w y hAt).differentiableAt (by simp)

/-- Exponentials of jet-bounded smooth functions.
Sketch: by `expJetForm_correct` (differentiability of jets from
`jet_differentiableAt`), `‖D^w e^h‖ ≤ (Σ_p ‖p.1‖ ∏ ‖D^{u} h‖) · ‖e^{h x}‖`.
By `expJetForm_shape` every `p.1 = 1` and there are at most `w.length` pieces,
each of length `≤ w.length ≤ N` (`expJetForm_length_le`), so each product is at
most `A ^ N` (as `1 ≤ A`); there are at most `w.length ! ≤ N !` terms
(`expJetForm_length_le_factorial`, `Nat.factorial_le`). -/
theorem jetBound_exp {h : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) {x : ComplexSpace d} (hx : x ∈ U)
    {N : ℕ} {A : ℝ} (hA : 1 ≤ A) (hhA : JetBound h x N A) :
    JetBound (fun y => Complex.exp (h y)) x N
      ((N.factorial : ℝ) * A ^ N * ‖Complex.exp (h x)‖) := by
  have hdiff : ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u h) y :=
    fun u y hy => jet_differentiableAt_local h u U hh hU y hy
  intro w hw
  have htermsNat : (expJetForm w).length ≤ N.factorial :=
    (expJetForm_length_le_factorial_local w).trans (Nat.factorial_le hw)
  have hterms : ((expJetForm w).length : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast htermsNat
  have hterm : ∀ p ∈ expJetForm w,
      ‖p.1‖ * ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod) ≤ A ^ N := by
    intro p hp
    rcases p with ⟨c, us⟩
    have hc : c = 1 := expJetForm_coeff_one_local w (c, us) hp
    have hprod : (us.map fun u => ‖complexIndependentJet u h x‖).prod ≤ A ^ us.length := by
      simpa using (list_prod_le_pow_of_bound (A := A)
        (us.map fun u => ‖complexIndependentJet u h x‖) (by linarith) (by
        intro b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        exact norm_nonneg (complexIndependentJet u h x)) (by
        intro b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        have huLen := (expJetForm_mem_sublist w (c, us) hp u hu).length_le
        exact hhA u (huLen.trans hw)))
    have hpieces : us.length ≤ w.length := expJetForm_piece_count_local w (c, us) hp
    have hpow : A ^ us.length ≤ A ^ N :=
      pow_le_pow_right₀ (by linarith) (hpieces.trans hw)
    rw [hc, norm_one, one_mul]
    exact hprod.trans hpow
  have hsum :
      ((expJetForm w).map fun p =>
        ‖p.1‖ * ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod)).sum
        ≤ (N.factorial : ℝ) * A ^ N := by
    calc
      _ ≤ ((expJetForm w).map fun _ => A ^ N).sum :=
        list_sum_le_sum_map _ _ _ hterm
      _ = ((expJetForm w).length : ℝ) * A ^ N :=
        list_sum_map_const _ _
      _ ≤ (N.factorial : ℝ) * A ^ N :=
        mul_le_mul_of_nonneg_right hterms (by positivity)
  have hEval :
      ‖expJetEval (expJetForm w) h x‖ ≤ (N.factorial : ℝ) * A ^ N := by
    calc
      ‖expJetEval (expJetForm w) h x‖ ≤
          ((expJetForm w).map fun p => ‖p.1‖ *
            ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod)).sum := by
        unfold expJetEval
        calc
          ‖((expJetForm w).map fun (c, us) =>
              c * ((us.map fun u => complexIndependentJet u h x).prod)).sum‖
              ≤ ((expJetForm w).map fun (c, us) =>
                  ‖c * ((us.map fun u => complexIndependentJet u h x).prod)‖).sum :=
                norm_list_sum_le_map _ _
          _ ≤ ((expJetForm w).map fun (c, us) =>
                ‖c‖ * ((us.map fun u => ‖complexIndependentJet u h x‖).prod)).sum := by
              apply list_sum_le_sum_map
              intro p _
              cases p with
              | mk c us =>
                change ‖c * ((us.map fun u => complexIndependentJet u h x).prod)‖ ≤
                  ‖c‖ * ((us.map fun u => ‖complexIndependentJet u h x‖).prod)
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (norm_list_prod_le_local us
                  (fun u => complexIndependentJet u h x)) (norm_nonneg _)
      _ ≤ (N.factorial : ℝ) * A ^ N := hsum
  calc
    ‖complexIndependentJet w (fun y => Complex.exp (h y)) x‖ =
        ‖expJetEval (expJetForm w) h x * Complex.exp (h x)‖ := by
          rw [expJetForm_correct w h U hU hdiff x hx]
    _ = ‖expJetEval (expJetForm w) h x‖ * ‖Complex.exp (h x)‖ := norm_mul _ _
    _ ≤ ((N.factorial : ℝ) * A ^ N) * ‖Complex.exp (h x)‖ :=
      mul_le_mul_of_nonneg_right hEval (norm_nonneg _)

end Hilbert16.ExponentialMonomial
