import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.RegionCalculus
/-! # Comparisons pulled back along growing maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology Nat ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Faà di Bruno's bound at a point where both maps are smooth. -/
theorem norm_iteratedFDeriv_comp_le_at {N M : ℕ} {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {G : Space M → Z} {Φ : Space N → Space M} {x : Space N} {n : ℕ}
    (hG : ContDiffAt ℝ n G (Φ x)) (hΦ : ContDiffAt ℝ n Φ x) {C D : ℝ}
    (hC : ∀ k ≤ n, ‖iteratedFDeriv ℝ k G (Φ x)‖ ≤ C)
    (hD : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k Φ x‖ ≤ D ^ k) :
    ‖iteratedFDeriv ℝ n (G ∘ Φ) x‖ ≤ n ! * C * D ^ n := by
  obtain ⟨t, ht, topen, hxt⟩ := _root_.mem_nhds_iff.1 (hG.eventually (natCast_ne_infty n))
  have near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n Φ y ∧ Φ y ∈ t :=
    (hΦ.eventually (natCast_ne_infty n)).and (hΦ.continuousAt.eventually_mem (topen.mem_nhds hxt))
  obtain ⟨s, hs, sopen, hxs⟩ := _root_.mem_nhds_iff.1 near
  have Gon : ContDiffOn ℝ n G t := fun y hy =>
    (show ContDiffAt ℝ n G y from ht hy).contDiffWithinAt
  have Φon : ContDiffOn ℝ n Φ s := fun y hy => (hs hy).1.contDiffWithinAt
  have maps : MapsTo Φ s t := fun y hy => (hs hy).2
  have fdb := norm_iteratedFDerivWithin_comp_le (g := G) (f := Φ) (n := n)
    (N := ((n : ℕ) : WithTop ℕ∞)) Gon Φon le_rfl topen.uniqueDiffOn sopen.uniqueDiffOn maps hxs
    (C := C) (D := D)
    (fun k hk => by
      rw [iteratedFDerivWithin_of_isOpen k topen (maps hxs)]
      exact hC k hk)
    (fun k hk1 hk => by
      rw [iteratedFDerivWithin_of_isOpen k sopen hxs]
      exact hD k hk1 hk)
  rwa [iteratedFDerivWithin_of_isOpen n sopen hxs] at fdb

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}
  {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}

/-- A family of maps takes small cut balls into small cut balls. -/
def MapsRegions (a : ℕ → Space N) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space N))
    (a' : ℕ → Space M) (power' : ℕ) (slice' : ℕ → Set (Space M))
    (Φ : ℕ → Space N → Space M) : Prop :=
  ∀ c' : ℝ, 0 < c' → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
    ∀ x ∈ region a ρ power slice c i, Φ i x ∈ region a' ρ power' slice' c' i

/-- The derivatives of a growing vector map, as powers of one scale. -/
theorem growth_powers {Φ : Space N → Space M} {x : Space N} {n B : ℕ} {r G : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hG : 0 < G) (hΦ : ContDiffAt ℝ n Φ x)
    (grow : ∀ l, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => Φ y l) x‖ * r ^ B ≤ G) :
    ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k Φ x‖ ≤ ((1 + G) / r ^ B) ^ k := by
  intro k hk1 hk
  have hrB : 0 < r ^ B := pow_pos hr B
  have D1 : 1 ≤ (1 + G) / r ^ B := by
    rw [le_div_iff₀ hrB]
    nlinarith [pow_le_one₀ (n := B) hr.le hr1]
  refine (norm_iteratedFDeriv_pi_le (hΦ.of_le (by exact_mod_cast hk)) (by positivity)
    fun l => ?_).trans (le_self_pow₀ D1 (by omega))
  rw [le_div_iff₀ hrB]
  linarith [grow l k hk]

/-- The scaling of the Faà di Bruno bound. -/
theorem faa_scale {r G : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hG : 0 ≤ G) {B j order : ℕ}
    (hj : j ≤ order) : ((1 + G) / r ^ B) ^ j * r ^ (order * B) ≤ (1 + G) ^ order := by
  have e : ((1 + G) / r ^ B) ^ j = (1 + G) ^ j / r ^ (B * j) := by
    rw [div_pow, ← pow_mul]
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hr _)]
  calc (1 + G) ^ j * r ^ (order * B) ≤ (1 + G) ^ order * r ^ (B * j) := by
        refine mul_le_mul (pow_le_pow_right₀ (by linarith) hj)
          (pow_le_pow_of_le_one hr.le hr1 ?_) (by positivity) (by positivity)
        rw [Nat.mul_comm order B]
        exact Nat.mul_le_mul_left B hj
    _ = (1 + G) ^ order * r ^ (B * j) := rfl

namespace NearIn

/-- A comparison on the target is pulled back along growing maps that
take small cut balls into small cut balls. The loss is `order` times
the growth loss of the map. Source: `05-elimination.tex:319–332`. -/
theorem comp_right {order A B : ℕ} {f g : ℕ → Space M → ℝ} {Φ : ℕ → Space N → Space M}
    (h : NearIn a' ρ power' slice' order A f g)
    (grow : ∀ l, GrowIn a ρ power slice order B (fun i x => Φ i x l))
    (maps : MapsRegions a ρ power slice a' power' slice' Φ) (le : order * B ≤ A)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn a ρ power slice order (A - order * B) (fun i x => f i (Φ i x))
      (fun i x => g i (Φ i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c', K, hc', hK, ev⟩ := h
  obtain ⟨c₁, hc₁, evm⟩ := maps c' hc'
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowIn.uniform grow nonneg
  refine ⟨min c₁ c₂, (order)! * K * (1 + G) ^ order, lt_min hc₁ hc₂, by positivity, ?_⟩
  filter_upwards [ev, evm, ev₂, unit] with i e em e₂ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₁ := mem_region_of_le scale (min_le_left _ _) hx
  have x₂ := mem_region_of_le scale (min_le_right _ _) hx
  obtain ⟨sf, sg, d⟩ := e _ (em x x₁)
  have sΦ : ContDiffAt ℝ order (Φ i) x := contDiffAt_pi.2 fun l => (e₂ x x₂ l).1
  refine ⟨sf.comp x sΦ, sg.comp x sΦ, fun j hj => ?_⟩
  have sd : ContDiffAt ℝ j (fun y => f i y - g i y) (Φ i x) :=
    (sf.sub sg).of_le (by exact_mod_cast hj)
  have fdb := norm_iteratedFDeriv_comp_le_at sd (sΦ.of_le (by exact_mod_cast hj))
    (C := K * ρ i ^ A) (D := (1 + G) / ρ i ^ B) (fun k hk => d k (hk.trans hj))
    (fun k hk1 hk => growth_powers hρ hu.2 hG sΦ (fun l j' hj' => (e₂ x x₂ l).2 j' hj')
      k hk1 (hk.trans hj))
  have split : ρ i ^ A = ρ i ^ (A - order * B) * ρ i ^ (order * B) := by
    rw [← pow_add, Nat.sub_add_cancel le]
  have sc := faa_scale hρ hu.2 hG.le (B := B) hj
  have eq : (fun z => f i (Φ i z) - g i (Φ i z)) = (fun y => f i y - g i y) ∘ Φ i := rfl
  rw [eq]
  calc ‖iteratedFDeriv ℝ j ((fun y => f i y - g i y) ∘ Φ i) x‖
      ≤ j ! * (K * ρ i ^ A) * ((1 + G) / ρ i ^ B) ^ j := fdb
    _ = j ! * K * ρ i ^ (A - order * B) * (((1 + G) / ρ i ^ B) ^ j * ρ i ^ (order * B)) := by
        rw [split]; ring
    _ ≤ j ! * K * ρ i ^ (A - order * B) * (1 + G) ^ order :=
        mul_le_mul_of_nonneg_left sc (by positivity)
    _ ≤ (order)! * K * ρ i ^ (A - order * B) * (1 + G) ^ order :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le hj) hK.le) (pow_nonneg hρ.le _)) (by positivity)
    _ = (order)! * K * (1 + G) ^ order * ρ i ^ (A - order * B) := by ring

end NearIn

namespace GrowIn

/-- Growth is pulled back along growing maps; the losses combine. -/
theorem comp_right {order B₀ B : ℕ} {f : ℕ → Space M → ℝ} {Φ : ℕ → Space N → Space M}
    (h : GrowIn a' ρ power' slice' order B₀ f)
    (grow : ∀ l, GrowIn a ρ power slice order B (fun i x => Φ i x l))
    (maps : MapsRegions a ρ power slice a' power' slice' Φ)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order (B₀ + order * B) (fun i x => f i (Φ i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c', K, hc', hK, ev⟩ := h
  obtain ⟨c₁, hc₁, evm⟩ := maps c' hc'
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowIn.uniform grow nonneg
  refine ⟨min c₁ c₂, (order)! * K * (1 + G) ^ order, lt_min hc₁ hc₂, by positivity, ?_⟩
  filter_upwards [ev, evm, ev₂, unit] with i e em e₂ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₁ := mem_region_of_le scale (min_le_left _ _) hx
  have x₂ := mem_region_of_le scale (min_le_right _ _) hx
  obtain ⟨sf, d⟩ := e _ (em x x₁)
  have sΦ : ContDiffAt ℝ order (Φ i) x := contDiffAt_pi.2 fun l => (e₂ x x₂ l).1
  refine ⟨sf.comp x sΦ, fun j hj => ?_⟩
  have hρ0 : 0 < ρ i ^ B₀ := pow_pos hρ B₀
  have fdb := norm_iteratedFDeriv_comp_le_at (sf.of_le (by exact_mod_cast hj))
    (sΦ.of_le (by exact_mod_cast hj))
    (C := K / ρ i ^ B₀) (D := (1 + G) / ρ i ^ B)
    (fun k hk => by rw [le_div_iff₀ hρ0]; exact d k (hk.trans hj))
    (fun k hk1 hk => growth_powers hρ hu.2 hG sΦ (fun l j' hj' => (e₂ x x₂ l).2 j' hj')
      k hk1 (hk.trans hj))
  have sc := faa_scale hρ hu.2 hG.le (B := B) hj
  have eq : (fun z => f i (Φ i z)) = f i ∘ Φ i := rfl
  rw [eq, pow_add]
  calc ‖iteratedFDeriv ℝ j (f i ∘ Φ i) x‖ * (ρ i ^ B₀ * ρ i ^ (order * B))
      ≤ j ! * (K / ρ i ^ B₀) * ((1 + G) / ρ i ^ B) ^ j * (ρ i ^ B₀ * ρ i ^ (order * B)) :=
        mul_le_mul_of_nonneg_right fdb (by positivity)
    _ = j ! * K * (((1 + G) / ρ i ^ B) ^ j * ρ i ^ (order * B)) * (ρ i ^ B₀ / ρ i ^ B₀) := by
        ring
    _ = j ! * K * (((1 + G) / ρ i ^ B) ^ j * ρ i ^ (order * B)) := by
        rw [div_self hρ0.ne', mul_one]
    _ ≤ j ! * K * (1 + G) ^ order := mul_le_mul_of_nonneg_left sc (by positivity)
    _ ≤ (order)! * K * (1 + G) ^ order :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le hj) hK.le) (by positivity)

end GrowIn

#print axioms norm_iteratedFDeriv_comp_le_at
#print axioms growth_powers
#print axioms faa_scale
#print axioms NearIn.comp_right
#print axioms GrowIn.comp_right

end Hilbert16.CleanRoom
