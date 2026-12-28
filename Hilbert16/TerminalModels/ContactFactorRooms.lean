import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.ContactEulerFields
import Hilbert16.TerminalModels.OriginalContactRooms
/-! # Contact charts as scalar-factor rooms -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric ContinuousLinearMap

/-- The contact Euler field stores the relative clock last and the state
immediately before it. A scalar factor stores the state last, so these two
slots are exchanged and every earlier coordinate stays fixed. -/
def swapLastTwoIndex (n : ℕ) : Fin (n + 1 + 1) ≃ Fin (n + 1 + 1) :=
  Equiv.swap ((Fin.last n).castSucc) (Fin.last (n + 1))

@[simp] lemma swapLastTwoIndex_last (n : ℕ) :
    swapLastTwoIndex n (Fin.last (n + 1)) = (Fin.last n).castSucc := by
  simp [swapLastTwoIndex]

@[simp] lemma swapLastTwoIndex_castSucc_last (n : ℕ) :
    swapLastTwoIndex n (Fin.last n).castSucc = Fin.last (n + 1) := by
  simp [swapLastTwoIndex]

lemma swapLastTwoIndex_of_ne {n : ℕ} {i : Fin (n + 1 + 1)}
    (h₁ : i ≠ (Fin.last n).castSucc) (h₂ : i ≠ Fin.last (n + 1)) :
    swapLastTwoIndex n i = i := by
  simpa [swapLastTwoIndex] using Equiv.swap_apply_of_ne_of_ne h₁ h₂

lemma swapLastTwoIndex_involutive {n : ℕ} (i : Fin (n + 1 + 1)) :
    swapLastTwoIndex n (swapLastTwoIndex n i) = i :=
  (swapLastTwoIndex n).left_inv i

def swapLastTwoCLM (n : ℕ) : ComplexSpace (n + 1 + 1) →L[ℂ] ComplexSpace (n + 1 + 1) :=
  pi fun i => proj (swapLastTwoIndex n i)

@[simp] lemma swapLastTwoCLM_apply (n : ℕ) (z : ComplexSpace (n + 1 + 1))
    (i : Fin (n + 1 + 1)) :
    swapLastTwoCLM n z i = z (swapLastTwoIndex n i) := by
  simp [swapLastTwoCLM]

lemma swapLastTwoCLM_involutive {n : ℕ} (z : ComplexSpace (n + 1 + 1)) :
    swapLastTwoCLM n (swapLastTwoCLM n z) = z := by
  ext i
  simp [swapLastTwoIndex_involutive]

def swapLastTwoReal (n : ℕ) (x : Space (n + 1 + 1)) : Space (n + 1 + 1) :=
  fun i => x (swapLastTwoIndex n i)

lemma swapLastTwo_complexify {n : ℕ} (x : Space (n + 1 + 1)) :
    swapLastTwoCLM n (complexify x) = complexify (swapLastTwoReal n x) := by
  ext i
  simp [swapLastTwoReal, complexify]

lemma dist_coord_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (z w : ∀ i, X i) (i : ι) :
    dist (z i) (w i) ≤ dist z w :=
  (dist_pi_le_iff dist_nonneg).1 le_rfl i

lemma swapLastTwo_dist_le {n : ℕ} (z w : ComplexSpace (n + 1 + 1)) :
    dist (swapLastTwoCLM n z) (swapLastTwoCLM n w) ≤ dist z w := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  simpa using dist_coord_le z w (swapLastTwoIndex n i)

lemma swapLastTwo_dist {n : ℕ} (z w : ComplexSpace (n + 1 + 1)) :
    dist (swapLastTwoCLM n z) (swapLastTwoCLM n w) = dist z w := by
  apply le_antisymm
  · exact swapLastTwo_dist_le z w
  · have hle := swapLastTwo_dist_le (swapLastTwoCLM n z) (swapLastTwoCLM n w)
    rwa [swapLastTwoCLM_involutive, swapLastTwoCLM_involutive] at hle

/-- Old ordinary coordinates, old profiles, and the state, with the relative
clock added last. This is the contact-field argument order. -/
def contactOrderedArgument {o p : ℕ} (ordinary : Space o) (profiles : Space p)
    (state clock : ℝ) : Space ((o + p) + 1 + 1) :=
  Fin.snoc (Fin.snoc (Fin.append ordinary profiles) state) clock

/-- The same data in scalar-factor order: ordinary, old profiles, relative
clock, then state. -/
def factorOrderedArgument {o p : ℕ} (ordinary : Space o) (profiles : Space p)
    (clock state : ℝ) : Space ((o + p) + 1 + 1) :=
  Fin.snoc (Fin.snoc (Fin.append ordinary profiles) clock) state

theorem swapLastTwoReal_factor_argument {o p : ℕ} (ordinary : Space o)
    (profiles : Space p) (clock state : ℝ) :
    swapLastTwoReal (o + p) (factorOrderedArgument ordinary profiles clock state) =
      contactOrderedArgument ordinary profiles state clock := by
  let n := o + p
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [swapLastTwoReal, factorOrderedArgument, contactOrderedArgument,
      Fin.snoc_castSucc, Fin.snoc_last]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [swapLastTwoReal, factorOrderedArgument, contactOrderedArgument,
        Fin.snoc_castSucc, Fin.snoc_last]
    · have h₁ : (k.castSucc.castSucc : Fin (n + 1 + 1)) ≠ (Fin.last n).castSucc := by
        intro h
        exact Fin.castSucc_ne_last k (Fin.castSucc_injective (n + 1) h)
      have h₂ : (k.castSucc.castSucc : Fin (n + 1 + 1)) ≠ Fin.last (n + 1) :=
        Fin.castSucc_ne_last _
      simp [swapLastTwoReal, factorOrderedArgument, contactOrderedArgument,
        swapLastTwoIndex_of_ne h₁ h₂, Fin.snoc_castSucc]

theorem factorOrderedArgument_eq_append {o p : ℕ} (ordinary : Space o)
    (profiles : Space p) (clock state : ℝ) :
    Fin.append (Fin.append ordinary (Fin.snoc profiles clock)) (fun _ : Fin 1 => state) =
      factorOrderedArgument ordinary profiles clock state := by
  rw [Fin.append_snoc, Fin.append_right_eq_snoc]
  rfl

/-- The contact Euler field, read in scalar-factor argument order. Its bound
is the contact bound, hence twice the original bound, and it does not depend
on a later profile tolerance. -/
def contactFactorField {o p : ℕ} (q : ℝ) (weight : Fin (o + p + 1) → ℝ)
    (g : BoundedAnalyticField (o + p + 1)) :
    BoundedAnalyticField (o + (p + 1) + 1) where
  domain := swapLastTwoCLM (o + p) ⁻¹' (contactEulerField q weight g).domain
  domain_open := (contactEulerField q weight g).domain_open.preimage
    (swapLastTwoCLM (o + p)).continuous
  value := fun z => (contactEulerField q weight g).value (swapLastTwoCLM (o + p) z)
  analytic := by
    intro z hz
    exact ((contactEulerField q weight g).analytic _ hz).comp
      ((swapLastTwoCLM (o + p)).analyticAt z)
  bound := (contactEulerField q weight g).bound
  bound_positive := (contactEulerField q weight g).bound_positive
  bounded := fun z hz => (contactEulerField q weight g).bounded _ hz
  real_values := by
    intro x hx
    have hfun : swapLastTwoCLM (o + p) (fun j => (x j : ℂ)) =
        fun j => ((swapLastTwoReal (o + p) x) j : ℂ) := by
      ext i
      simp only [swapLastTwoCLM_apply, swapLastTwoReal]
    have hpre : swapLastTwoCLM (o + p) (fun j => (x j : ℂ)) ∈
        (contactEulerField q weight g).domain :=
      Set.mem_preimage.mp hx
    have hmem : (fun j => ((swapLastTwoReal (o + p) x) j : ℂ)) ∈
        (contactEulerField q weight g).domain :=
      hfun ▸ hpre
    have him := (contactEulerField q weight g).real_values
      (swapLastTwoReal (o + p) x) hmem
    exact hfun.symm ▸ him

theorem contactFactorField_bound {o p : ℕ} (q : ℝ) (weight : Fin (o + p + 1) → ℝ)
    (g : BoundedAnalyticField (o + p + 1)) :
    (contactFactorField q weight g).bound = 2 * g.bound := by
  rfl

theorem contactFactorField_real_value {o p : ℕ} (q : ℝ) (weight : Fin (o + p + 1) → ℝ)
    (g : BoundedAnalyticField (o + p + 1)) (x : Space (o + (p + 1) + 1)) :
    (contactFactorField q weight g).realValue x =
      (contactEulerField q weight g).realValue (swapLastTwoReal (o + p) x) := by
  change ((contactEulerField q weight g).value
    (swapLastTwoCLM (o + p) (complexify x))).re = _
  rw [swapLastTwo_complexify]
  unfold BoundedAnalyticField.realValue complexify
  rfl

theorem contactFactorField_argument_value {o p : ℕ} (q : ℝ)
    (weight : Fin (o + p + 1) → ℝ) (g : BoundedAnalyticField (o + p + 1))
    (ordinary : Space o) (profiles : Space p) (clock state : ℝ) :
    (contactFactorField q weight g).realValue
        (factorOrderedArgument ordinary profiles clock state) =
      (contactEulerField q weight g).realValue
        (contactOrderedArgument ordinary profiles state clock) := by
  rw [contactFactorField_real_value, swapLastTwoReal_factor_argument]

theorem contactFactorField_chart_room {o p : ℕ} (q : ℝ) (weight : Fin (o + p + 1) → ℝ)
    (g : BoundedAnalyticField (o + p + 1)) (chartCenter : ComplexSpace (o + p + 1))
    (room : ℝ) (_hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField q weight g).domain) :
    ball (swapLastTwoCLM (o + p) (Fin.snoc chartCenter (0 : ℂ))) (4 * room) ⊆
      (contactFactorField q weight g).domain := by
  intro z hz
  change swapLastTwoCLM (o + p) z ∈ (contactEulerField q weight g).domain
  apply hball
  rw [mem_ball] at hz ⊢
  have hc : Fin.snoc chartCenter (0 : ℂ) =
      swapLastTwoCLM (o + p) (swapLastTwoCLM (o + p) (Fin.snoc chartCenter (0 : ℂ))) :=
    (swapLastTwoCLM_involutive (Fin.snoc chartCenter (0 : ℂ))).symm
  rw [hc, swapLastTwo_dist (n := o + p)]
  exact hz

/-- The original larger room determines finitely many contact centers before
every later profile tolerance. Exchanging the last two coordinates sends each
center to the center of a ball of radius twice the common contact room. That
radius is the scalar-factor radius whose doubled ball is the fourfold contact
room, and the common bound is twice the original bound.
Source: 09-subdivision.tex:115–145,384–401; 10-terminal.tex:64–80. -/
theorem contact_scalar_factor_rooms {o p : ℕ} (q : ℝ) (weight : Fin (o + p + 1) → ℝ)
    (g : BoundedAnalyticField (o + p + 1)) (center : ComplexSpace (o + p + 1))
    (radius : ℝ) (hradius : 0 < radius)
    (hlarger : ball center (2 * radius) ⊆ g.domain) :
    ∃ (width room : ℝ) (count : ℕ) (chartCenter : Fin count → ComplexSpace (o + p + 1)),
      0 < width ∧ width ≤ (1 / 2 : ℝ) ∧ 0 < room ∧
      (∀ j, chartCenter j ∈ closedBall center (3 * radius / 2) ∧
        ball (Fin.snoc (chartCenter j) (0 : ℂ)) (4 * room) ⊆
          (contactEulerField q weight g).domain) ∧
      ∀ x ∈ ball center radius, ∀ s : ℝ, |s| < width →
        ∃ j, swapLastTwoCLM (o + p)
            (Fin.snoc (fun k => x k * ((1 + s) ^ (-weight k) : ℝ)) (s : ℂ)) ∈
          ball (swapLastTwoCLM (o + p) (Fin.snoc (chartCenter j) (0 : ℂ))) (2 * room) := by
  obtain ⟨width, room, count, chartCenter, hwidth, hhalf, hroom, hcenters, hcover⟩ :=
    original_contact_uniform_rooms q weight g center radius hradius hlarger
  refine ⟨width, room, count, chartCenter, hwidth, hhalf, hroom, hcenters, ?_⟩
  intro x hx s hs
  obtain ⟨j, hj⟩ := hcover x hx s hs
  refine ⟨j, ?_⟩
  rw [mem_ball] at hj ⊢
  have hdist := swapLastTwo_dist (n := o + p)
    (Fin.snoc (fun k => x k * ((1 + s) ^ (-weight k) : ℝ)) (s : ℂ))
    (Fin.snoc (chartCenter j) (0 : ℂ))
  rw [hdist]
  exact lt_of_lt_of_le hj (by linarith)

/-- Each contact chart is a scalar factor before any later profile tolerance.
The factor is assembled in the proof, so later statements can use its radius,
bound, center, and clock-shifted value without unfolding the analytic field. -/
theorem exists_contact_scalar_factor {a o p : ℕ} (ordinary : Space a → Space o) (q : ℝ)
    (weight : Fin (o + p + 1) → ℝ) (g : BoundedAnalyticField (o + p + 1))
    (chartCenter : ComplexSpace (o + p + 1)) (room : ℝ) (hroom : 0 < room)
    (hball : ball (Fin.snoc chartCenter (0 : ℂ)) (4 * room) ⊆
      (contactEulerField q weight g).domain) :
    ∃ factor : ScalarFactor a (p + 1),
      factor.ordinaryCount = o ∧
      factor.radius = 2 * room ∧
      factor.field.bound = 2 * g.bound ∧
      HEq factor.center (swapLastTwoCLM (o + p) (Fin.snoc chartCenter (0 : ℂ))) ∧
      ball factor.center (2 * factor.radius) ⊆ factor.field.domain ∧
      ∀ (p₀ : Space a) (profiles : Space p) (clock state : ℝ),
        factor.value p₀ (Fin.snoc profiles clock) state =
          (contactEulerField q weight g).realValue
            (contactOrderedArgument (ordinary p₀) profiles state clock) := by
  let factor : ScalarFactor a (p + 1) :=
    { ordinaryCount := o
      ordinary := ordinary
      center := swapLastTwoCLM (o + p) (Fin.snoc chartCenter (0 : ℂ))
      radius := 2 * room
      radius_positive := mul_pos (by norm_num : (0 : ℝ) < 2) hroom
      field := contactFactorField q weight g
      larger_room := by
        intro z hz
        apply contactFactorField_chart_room q weight g chartCenter room hroom hball
        change dist z (swapLastTwoCLM (o + p) (Fin.snoc chartCenter (0 : ℂ))) <
          2 * (2 * room) at hz
        rw [show (2 : ℝ) * (2 * room) = 4 * room by ring] at hz
        exact hz }
  refine ⟨factor, rfl, rfl, rfl, HEq.rfl, factor.larger_room, ?_⟩
  intro p₀ profiles clock state
  rw [ScalarFactor.value, ScalarFactor.arguments, factorOrderedArgument_eq_append]
  exact contactFactorField_argument_value q weight g (ordinary p₀) profiles clock state

#print axioms contactFactorField
#print axioms contactFactorField_bound
#print axioms contactFactorField_real_value
#print axioms contactFactorField_argument_value
#print axioms contactFactorField_chart_room
#print axioms contact_scalar_factor_rooms
#print axioms exists_contact_scalar_factor

end Hilbert16.TerminalModels
