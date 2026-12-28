import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.JetBoundAdd
import Hilbert16.ExponentialMonomial.Pending.JetBoundConst
import Hilbert16.ExponentialMonomial.Pending.JetBoundConstMul
import Hilbert16.ExponentialMonomial.Pending.JetBoundExp
import Hilbert16.ExponentialMonomial.Pending.JetBoundMul
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# Jet bounds along the sublists of one word

The jet of a product or of an exponential along a word is a finite
combination of jets of the factors along sublists of that word. Bounds on the
sublists of a single word are therefore closed under sums, products and
exponentials, with constants depending only on the length of the word.
Source: 04-calculus.tex:101–109,280–313.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {d : ℕ}

/-- Every jet of `f` at `x` along a sublist of `w` has norm at most `B`. -/
def SubJetBound (f : ComplexSpace d → ℂ) (x : ComplexSpace d)
    (w : List (ComplexDerivativeSlot d)) (B : ℝ) : Prop :=
  ∀ v, v.Sublist w → ‖complexIndependentJet v f x‖ ≤ B

namespace SubJetBound

variable {f g : ComplexSpace d → ℂ} {x : ComplexSpace d} {w : List (ComplexDerivativeSlot d)}

theorem nonneg {B : ℝ} (h : SubJetBound f x w B) : 0 ≤ B :=
  (norm_nonneg _).trans (h [] (List.nil_sublist w))

theorem mono {B B' : ℝ} (hB : B ≤ B') (h : SubJetBound f x w B) : SubJetBound f x w B' :=
  fun v hv => (h v hv).trans hB

theorem sublist {B : ℝ} {w' : List (ComplexDerivativeSlot d)} (hw : w'.Sublist w)
    (h : SubJetBound f x w B) : SubJetBound f x w' B :=
  fun v hv => h v (hv.trans hw)

theorem of_jetBound {N : ℕ} {B : ℝ} (hN : w.length ≤ N) (h : JetBound f x N B) :
    SubJetBound f x w B :=
  fun v hv => h v ((List.Sublist.length_le hv).trans hN)

/-- The value itself is bounded by the bound. -/
theorem value_le {B : ℝ} (h : SubJetBound f x w B) : ‖f x‖ ≤ B :=
  h [] (List.nil_sublist w)

end SubJetBound

theorem subJetBound_const (c : ℂ) (x : ComplexSpace d) (w : List (ComplexDerivativeSlot d)) :
    SubJetBound (fun _ => c) x w ‖c‖ :=
  SubJetBound.of_jetBound le_rfl (jetBound_const c x w.length)

theorem subJetBound_add {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d} (hx : x ∈ U)
    {w : List (ComplexDerivativeSlot d)} {A B : ℝ}
    (hfA : SubJetBound f x w A) (hgB : SubJetBound g x w B) :
    SubJetBound (fun y => f y + g y) x w (A + B) := by
  intro v hv
  rw [independentJet_add hU hf hg v hx]
  exact (norm_add_le _ _).trans (add_le_add (hfA v hv) (hgB v hv))

theorem subJetBound_mul {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace d} (hx : x ∈ U)
    {w : List (ComplexDerivativeSlot d)} {A B : ℝ}
    (hfA : SubJetBound f x w A) (hgB : SubJetBound g x w B) :
    SubJetBound (fun y => f y * g y) x w ((2 : ℝ) ^ w.length * A * B) := by
  intro v hv
  have hA : 0 ≤ A := hfA.nonneg
  have hB : 0 ≤ B := hgB.nonneg
  calc
    ‖complexIndependentJet v (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ v.length * A * B :=
      norm_independentJet_mul_le hU hf hg v hx hA hB
        (fun u hu => hfA u (hu.trans hv)) (fun u hu => hgB u (hu.trans hv))
    _ ≤ (2 : ℝ) ^ w.length * A * B := by
      have hpow : (2 : ℝ) ^ v.length ≤ (2 : ℝ) ^ w.length :=
        pow_le_pow_right₀ (by norm_num) (List.Sublist.length_le hv)
      have hAB : 0 ≤ A * B := mul_nonneg hA hB
      nlinarith

private theorem expJetSplit_length_sub (s : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) :
    (expJetSplit s us).length = us.length := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [expJetSplit, ih]

private theorem expJetSplit_piece_length_sub (s : ComplexDerivativeSlot d)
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

private theorem expJetForm_coeff_one_sub :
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

private theorem expJetForm_piece_count_sub :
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
    · have hlen := expJetSplit_piece_length_sub s us vs hvs
      simp only [Prod.snd, List.length_cons]
      omega
    · rcases hp with heq
      subst p
      simp only [Prod.snd, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem list_sum_map_const_sub {α β : Type*} [Semiring β] (l : List α) (c : β) :
    (l.map fun _ => c).sum = (l.length : β) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    rw [ih, add_mul, one_mul]
    ac_rfl

private theorem list_sum_le_sum_map_nat_sub {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem expJetForm_length_le_factorial_sub :
    ∀ w : List (ComplexDerivativeSlot d),
      (expJetForm w).length ≤ w.length.factorial := by
  intro w
  induction w with
  | nil => simp [expJetForm]
  | cons s w ih =>
    have hflat :
        (expJetForm (s :: w)).length =
          ((expJetForm w).map fun p => p.2.length + 1).sum := by
      simp [expJetForm, expJetSplit_length_sub]
    have hterm : ∀ p ∈ expJetForm w, p.2.length + 1 ≤ w.length + 1 := by
      intro p hp
      have hp' := expJetForm_piece_count_sub w p hp
      omega
    have hsum := list_sum_le_sum_map_nat_sub (expJetForm w)
      (fun p => p.2.length + 1) (fun _ => w.length + 1) hterm
    rw [hflat]
    calc
      ((expJetForm w).map fun p => p.2.length + 1).sum
          ≤ ((expJetForm w).map fun _ => w.length + 1).sum := hsum
      _ = (w.length + 1) * (expJetForm w).length := by
        rw [list_sum_map_const_sub]
        exact Nat.mul_comm _ _
      _ ≤ (w.length + 1) * w.length.factorial := Nat.mul_le_mul_left _ ih
      _ = (w.length + 1).factorial := by rw [Nat.factorial_succ]
      _ = (s :: w).length.factorial := by simp

private theorem list_prod_le_pow_of_bound_sub (l : List ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ a ∈ l, 0 ≤ a) (hl : ∀ a ∈ l, a ≤ A) : l.prod ≤ A ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ b ∈ l, b ≤ A := fun b hb => hl b (by simp [hb])
    have hprod_nonneg : 0 ≤ l.prod := List.prod_nonneg fun b hb => h0 b (by simp [hb])
    calc
      (a :: l).prod = a * l.prod := by simp
      _ ≤ A * (A ^ l.length) :=
        mul_le_mul ha (ih (fun b hb => h0 b (by simp [hb])) hl') hprod_nonneg hA
      _ = A ^ (a :: l).length := by simp [pow_succ, mul_comm]

private theorem norm_list_prod_le_sub {α : Type*} (l : List α) (f : α → ℂ) :
    ‖(l.map f).prod‖ ≤ (l.map fun a => ‖f a‖).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

private theorem jet_contDiffAt_sub (F : ComplexSpace d → ℂ)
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

private theorem jet_differentiableAt_sub (F : ComplexSpace d → ℂ)
    (w : List (ComplexDerivativeSlot d)) (s : Set (ComplexSpace d))
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F s) (hs : IsOpen s)
    (y : ComplexSpace d) (hy : y ∈ s) :
    DifferentiableAt ℝ (fun x => complexIndependentJet w F x) y := by
  have hAt : ContDiffAt ℝ (⊤ : ℕ∞) F y := hF.contDiffAt (hs.mem_nhds hy)
  exact (jet_contDiffAt_sub F w y hAt).differentiableAt (by simp)

/-- Exponentials of bounded smooth functions along the sublists of one word. -/
theorem subJetBound_exp {h : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) {x : ComplexSpace d} (hx : x ∈ U)
    {w : List (ComplexDerivativeSlot d)} {A : ℝ} (hA : 1 ≤ A) (hhA : SubJetBound h x w A) :
    SubJetBound (fun y => Complex.exp (h y)) x w
      ((w.length.factorial : ℝ) * A ^ w.length * ‖Complex.exp (h x)‖) := by
  have hdiff : ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u h) y :=
    fun u y hy => jet_differentiableAt_sub h u U hh hU y hy
  intro v hv
  have hvw : v.length ≤ w.length := List.Sublist.length_le hv
  have htermsNat : (expJetForm v).length ≤ w.length.factorial :=
    (expJetForm_length_le_factorial_sub v).trans (Nat.factorial_le hvw)
  have hterms : ((expJetForm v).length : ℝ) ≤ (w.length.factorial : ℝ) := by
    exact_mod_cast htermsNat
  have hterm : ∀ p ∈ expJetForm v,
      ‖p.1‖ * ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod) ≤ A ^ w.length := by
    intro p hp
    rcases p with ⟨c, us⟩
    have hc : c = 1 := expJetForm_coeff_one_sub v (c, us) hp
    have hprod : (us.map fun u => ‖complexIndependentJet u h x‖).prod ≤ A ^ us.length := by
      simpa using (list_prod_le_pow_of_bound_sub (A := A)
        (us.map fun u => ‖complexIndependentJet u h x‖) (by linarith) (by
        intro b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        exact norm_nonneg (complexIndependentJet u h x)) (by
        intro b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        exact hhA u ((expJetForm_mem_sublist v (c, us) hp u hu).trans hv)))
    have hpieces : us.length ≤ v.length := expJetForm_piece_count_sub v (c, us) hp
    have hpow : A ^ us.length ≤ A ^ w.length :=
      pow_le_pow_right₀ (by linarith) (hpieces.trans hvw)
    rw [hc, norm_one, one_mul]
    exact hprod.trans hpow
  have hsum :
      ((expJetForm v).map fun p =>
        ‖p.1‖ * ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod)).sum
        ≤ (w.length.factorial : ℝ) * A ^ w.length := by
    calc
      _ ≤ ((expJetForm v).map fun _ => A ^ w.length).sum :=
        list_sum_le_sum_map _ _ _ hterm
      _ = ((expJetForm v).length : ℝ) * A ^ w.length :=
        list_sum_map_const_sub _ _
      _ ≤ (w.length.factorial : ℝ) * A ^ w.length :=
        mul_le_mul_of_nonneg_right hterms (by positivity)
  have hEval :
      ‖expJetEval (expJetForm v) h x‖ ≤ (w.length.factorial : ℝ) * A ^ w.length := by
    calc
      ‖expJetEval (expJetForm v) h x‖ ≤
          ((expJetForm v).map fun p => ‖p.1‖ *
            ((p.2.map fun u => ‖complexIndependentJet u h x‖).prod)).sum := by
        unfold expJetEval
        calc
          ‖((expJetForm v).map fun (c, us) =>
              c * ((us.map fun u => complexIndependentJet u h x).prod)).sum‖
              ≤ ((expJetForm v).map fun (c, us) =>
                  ‖c * ((us.map fun u => complexIndependentJet u h x).prod)‖).sum :=
                norm_list_sum_le_map _ _
          _ ≤ ((expJetForm v).map fun (c, us) =>
                ‖c‖ * ((us.map fun u => ‖complexIndependentJet u h x‖).prod)).sum := by
              apply list_sum_le_sum_map
              intro p _
              cases p with
              | mk c us =>
                change ‖c * ((us.map fun u => complexIndependentJet u h x).prod)‖ ≤
                  ‖c‖ * ((us.map fun u => ‖complexIndependentJet u h x‖).prod)
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (norm_list_prod_le_sub us
                  (fun u => complexIndependentJet u h x)) (norm_nonneg _)
      _ ≤ (w.length.factorial : ℝ) * A ^ w.length := hsum
  calc
    ‖complexIndependentJet v (fun y => Complex.exp (h y)) x‖ =
        ‖expJetEval (expJetForm v) h x * Complex.exp (h x)‖ := by
          rw [expJetForm_correct v h U hU hdiff x hx]
    _ = ‖expJetEval (expJetForm v) h x‖ * ‖Complex.exp (h x)‖ := norm_mul _ _
    _ ≤ ((w.length.factorial : ℝ) * A ^ w.length) * ‖Complex.exp (h x)‖ :=
      mul_le_mul_of_nonneg_right hEval (norm_nonneg _)

/-- Constant multiples, through the product rule. -/
theorem subJetBound_const_mul {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U) (c : ℂ)
    {w : List (ComplexDerivativeSlot d)} {A : ℝ} (hfA : SubJetBound f x w A) :
    SubJetBound (fun y => c * f y) x w ((2 : ℝ) ^ w.length * ‖c‖ * A) :=
  subJetBound_mul hU contDiffOn_const hf hx (subJetBound_const c x w) hfA

#print axioms subJetBound_exp

end Hilbert16.ExponentialMonomial
