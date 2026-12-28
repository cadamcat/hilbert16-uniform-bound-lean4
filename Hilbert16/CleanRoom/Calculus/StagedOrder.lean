import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
/-! # Orders with all derivatives at one stage

The estimates of a finite request are taken in stages. A stage fixes finitely many labels and transitions, and its filter
asks at them every number of derivatives and every constant. A family of functions has an order when one stage gives it with
all derivatives, so the labels and transitions which pay an order do not depend on the number of derivatives. Finitely many
stages have a common later one. Therefore the orders form again a filtration of the ring of families.
Source: `03-separation.tex:91–112,1107–1115`; `04-calculus.tex:101–109,291–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {I T : Type*} [SemilatticeSup T] [OrderBot T] {d e q : ℕ}

theorem JetOrder.at_filter {N : ℕ} {H H' : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d} {M : ℝ}
    {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) (le : H' ≤ H) : JetOrder H' Λ X N M u :=
  ⟨h.smooth.filter_mono le, fun w hw L hL => (h.word w hw L hL).filter_mono le⟩

/-- Later stages have finer filters, and the scale is large at the first one. -/
structure Stages (H : T → Filter I) (Λ : I → ℝ) : Prop where
  anti : Antitone H
  first_large : Tendsto Λ (H ⊥) atTop

variable {H : T → Filter I} {Λ : I → ℝ}

theorem Stages.large (Q : Stages H Λ) (t : T) : Tendsto Λ (H t) atTop := Q.first_large.mono_left (Q.anti bot_le)

theorem Stages.first (Q : Stages H Λ) {p : I → Prop} (h : ∀ᶠ i in H ⊥, p i) (t : T) : ∀ᶠ i in H t, p i :=
  h.filter_mono (Q.anti bot_le)

/-- The stages of the points of the segments. -/
theorem Stages.segments (Q : Stages H Λ) : Stages (fun t => segments (H t)) (fun p : I × ℝ => Λ p.1) :=
  ⟨fun _ _ le => Filter.prod_mono (Q.anti le) le_rfl, segments_large Q.first_large⟩

/-- Order `M` with all derivatives at one stage. Source: `04-calculus.tex:101–109,291–306`. -/
def Order (H : T → Filter I) (Λ : I → ℝ) (X : I → ComplexSpace d) (M : ℝ) (u : I → ComplexSpace d → ℂ) : Prop :=
  ∃ t, ∀ N, JetOrder (H t) Λ X N M u

/-- Every order with all derivatives at one stage. Source: `04-calculus.tex:101–127`. -/
def Negligible (H : T → Filter I) (Λ : I → ℝ) (X : I → ComplexSpace d) (u : I → ComplexSpace d → ℂ) : Prop :=
  ∃ t, ∀ N M, JetOrder (H t) Λ X N M u

variable {X : I → ComplexSpace d} {M M' : ℝ} {u v : I → ComplexSpace d → ℂ}

theorem Order.first (h : ∀ N, JetOrder (H ⊥) Λ X N M u) : Order H Λ X M u := ⟨⊥, h⟩

namespace Order

variable (Q : Stages H Λ)

include Q in
theorem later {t t' : T} (le : t ≤ t') {N : ℕ} (h : JetOrder (H t) Λ X N M u) : JetOrder (H t') Λ X N M u :=
  h.at_filter (Q.anti le)

theorem mono (h : Order H Λ X M u) (le : M' ≤ M) : Order H Λ X M' u := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => (h N).mono le⟩

theorem zero (M : ℝ) : Order H Λ X M 0 := ⟨⊥, fun N => JetOrder.zero N M⟩

theorem neg (h : Order H Λ X M u) : Order H Λ X M (-u) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => (h N).neg⟩

include Q in
theorem add (hu : Order H Λ X M u) (hv : Order H Λ X M v) : Order H Λ X M (u + v) := by
  obtain ⟨t, hu⟩ := hu
  obtain ⟨t', hv⟩ := hv
  exact ⟨t ⊔ t', fun N => (later Q le_sup_left (hu N)).add (Q.large _) (later Q le_sup_right (hv N))⟩

include Q in
theorem mul (hu : Order H Λ X M u) (hv : Order H Λ X M' v) : Order H Λ X (M + M') (u * v) := by
  obtain ⟨t, hu⟩ := hu
  obtain ⟨t', hv⟩ := hv
  exact ⟨t ⊔ t', fun N => (later Q le_sup_left (hu N)).mul (Q.large _) (later Q le_sup_right (hv N))⟩

include Q in
theorem congr (h : Order H Λ X M u) {t' : T} (eq : ∀ᶠ i in H t', u i =ᶠ[𝓝 (X i)] v i) : Order H Λ X M v := by
  obtain ⟨t, h⟩ := h
  exact ⟨t ⊔ t', fun N => (later Q le_sup_left (h N)).congr (eq.filter_mono (Q.anti le_sup_right))⟩

theorem same (h : Order H Λ X M u) (eq : ∀ i y, u i y = v i y) : Order H Λ X M v := by
  have : u = v := funext fun i => funext fun y => eq i y
  rwa [← this]

include Q in
theorem sum {ι : Type*} (S : Finset ι) {u : ι → I → ComplexSpace d → ℂ} (h : ∀ j ∈ S, Order H Λ X M (u j)) :
    Order H Λ X M (∑ j ∈ S, u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero M
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j S)).add Q (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

include Q in
theorem smul (h : Order H Λ X M u) (c : ℂ) : Order H Λ X M fun i y => c * u i y := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => (h N).smul (Q.large t) c⟩

include Q in
theorem wirt (h : Order H Λ X M u) (c : Fin d) : Order H Λ X M fun i => wirt c (u i) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => (h (N + 1)).wirt (Q.large t) c⟩

theorem smooth (h : Order H Λ X M u) : ∃ t, ∀ᶠ i in H t, SmoothAt (u i) (X i) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, (h 0).smooth⟩

/-- Finitely many orders hold at one stage. -/
theorem common {ι : Type*} (Q : Stages H Λ) (S : Finset ι) {M : ι → ℝ} {u : ι → I → ComplexSpace d → ℂ}
    (h : ∀ j ∈ S, Order H Λ X (M j) (u j)) : ∃ t, ∀ j ∈ S, ∀ N, JetOrder (H t) Λ X N (M j) (u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert j S hj ih =>
    obtain ⟨t, ht⟩ := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    obtain ⟨t', ht'⟩ := h j (Finset.mem_insert_self j S)
    refine ⟨t ⊔ t', fun l hl N => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact later Q le_sup_right (ht' N)
    · exact later Q le_sup_left (ht l hl N)

end Order

namespace Negligible

variable (Q : Stages H Λ)

theorem order (h : Negligible H Λ X u) (M : ℝ) : Order H Λ X M u := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => h N M⟩

theorem zero : Negligible H Λ X (0 : I → ComplexSpace d → ℂ) := ⟨⊥, fun N M => JetOrder.zero N M⟩

theorem neg (h : Negligible H Λ X u) : Negligible H Λ X (-u) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N M => (h N M).neg⟩

include Q in
theorem add (hu : Negligible H Λ X u) (hv : Negligible H Λ X v) : Negligible H Λ X (u + v) := by
  obtain ⟨t, hu⟩ := hu
  obtain ⟨t', hv⟩ := hv
  exact ⟨t ⊔ t', fun N M => (Order.later Q le_sup_left (hu N M)).add (Q.large _) (Order.later Q le_sup_right (hv N M))⟩

include Q in
theorem mul_order (hu : Negligible H Λ X u) (hv : Order H Λ X M v) : Negligible H Λ X (u * v) := by
  obtain ⟨t, hu⟩ := hu
  obtain ⟨t', hv⟩ := hv
  refine ⟨t ⊔ t', fun N L => ?_⟩
  have := (Order.later Q le_sup_left (hu N (L - M))).mul (Q.large _) (Order.later Q (t := t') (t' := t ⊔ t') le_sup_right (hv N))
  rwa [sub_add_cancel] at this

include Q in
theorem order_mul (hu : Order H Λ X M u) (hv : Negligible H Λ X v) : Negligible H Λ X (u * v) := by
  rw [mul_comm]
  exact hv.mul_order Q hu

include Q in
theorem congr (h : Negligible H Λ X u) {t' : T} (eq : ∀ᶠ i in H t', u i =ᶠ[𝓝 (X i)] v i) : Negligible H Λ X v := by
  obtain ⟨t, h⟩ := h
  exact ⟨t ⊔ t', fun N M => (Order.later Q le_sup_left (h N M)).congr (eq.filter_mono (Q.anti le_sup_right))⟩

include Q in
theorem wirt (h : Negligible H Λ X u) (c : Fin d) : Negligible H Λ X fun i => wirt c (u i) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N M => (h (N + 1) M).wirt (Q.large t) c⟩

end Negligible

#print axioms Order.mul
#print axioms Negligible.mul_order

end Hilbert16.CleanRoom.Series
