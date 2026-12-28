import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.ParamIntegral
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
/-! # One growing family evaluated at two close argument maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric MeasureTheory
open scoped Topology Interval Nat ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}
  {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}

/-- The points where a function is smooth to a finite order form an open set. -/
theorem isOpen_contDiffAt (g : Space M → ℝ) (n : ℕ) :
    IsOpen {p | ContDiffAt ℝ n g p} :=
  isOpen_iff_mem_nhds.2 fun p hp =>
    (show ContDiffAt ℝ n g p from hp).eventually (natCast_ne_infty n)

namespace NearIn

/-- A growing family on the target, evaluated at two close argument maps
that take small cut balls into small cut balls with convex slices. The
comparison pays `order` times the growth of the arguments and the growth
of the family. Source: `05-elimination.tex:319–332`. -/
theorem comp_family {order A B Bg : ℕ} {g : ℕ → Space M → ℝ} {F F' : ℕ → Space N → Space M}
    (close : ∀ l, NearIn a ρ power slice (order + 1) A (fun i x => F i x l)
      (fun i x => F' i x l))
    (grow : ∀ l, GrowIn a ρ power slice order B (fun i x => F' i x l))
    (gGrow : GrowIn a' ρ power' slice' (order + 2) Bg g)
    (convex : ∀ i, Convex ℝ (slice' i))
    (maps : MapsRegions a ρ power slice a' power' slice' F)
    (maps' : MapsRegions a ρ power slice a' power' slice' F')
    (le : order * B + Bg ≤ A) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn a ρ power slice order (A - (order * B + Bg)) (fun i x => g i (F i x))
      (fun i x => g i (F' i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c', Kg, hc', hKg, evg⟩ := gGrow
  obtain ⟨cm, hcm, evm⟩ := maps c' hc'
  obtain ⟨cm', hcm', evm'⟩ := maps' c' hc'
  obtain ⟨c₁, K, hc₁, hK, ev₁⟩ := NearIn.uniform close nonneg
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowIn.uniform grow nonneg
  let B' : (Space M →L[ℝ] ℝ) →L[ℝ] Space M →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (Space M →L[ℝ] ℝ)
  let Ĝ : ℝ := (order)! * Kg * (1 + G + K) ^ order
  have hĜ : 0 ≤ Ĝ := by positivity
  refine ⟨min (min c₁ c₂) (min cm cm'), (‖B'‖ + 1) * 2 ^ order * (K * (Ĝ + 1)),
    lt_min (lt_min hc₁ hc₂) (lt_min hcm hcm'), by positivity, ?_⟩
  filter_upwards [evg, evm, evm', ev₁, ev₂, unit] with i eg em em' e₁ e₂ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₁ := mem_region_of_le scale ((min_le_left _ _).trans (min_le_left _ _)) hx
  have x₂ := mem_region_of_le scale ((min_le_left _ _).trans (min_le_right _ _)) hx
  have xm := mem_region_of_le scale ((min_le_right _ _).trans (min_le_left _ _)) hx
  have xm' := mem_region_of_le scale ((min_le_right _ _).trans (min_le_right _ _)) hx
  have Fx := em x xm
  have F'x := em' x xm'
  have cvx : Convex ℝ (region a' ρ power' slice' c' i) := (convex_ball _ _).inter (convex i)
  have segx : ∀ t ∈ Icc (0 : ℝ) 1,
      F' i x + t • (F i x - F' i x) ∈ region a' ρ power' slice' c' i :=
    fun t ht => cvx.add_smul_sub_mem F'x Fx ht
  let Vg : Set (Space M) := {p | ContDiffAt ℝ (order + 2 : ℕ) (g i) p}
  have Vopen : IsOpen Vg := isOpen_contDiffAt (g i) (order + 2)
  have segV : ∀ t ∈ Icc (0 : ℝ) 1, F' i x + t • (F i x - F' i x) ∈ Vg :=
    fun t ht => (eg _ (segx t ht)).1
  have sFx : ContDiffAt ℝ (order + 1 : ℕ) (F i) x := contDiffAt_pi.2 fun l => (e₁ x x₁ l).1
  have sF'x : ContDiffAt ℝ (order + 1 : ℕ) (F' i) x := contDiffAt_pi.2 fun l => (e₁ x x₁ l).2.1
  -- the segments of nearby points stay where `g` is smooth
  have tube : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, F' i y + t • (F i y - F' i y) ∈ Vg := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have inner : ContDiffAt ℝ (order + 1 : ℕ)
        (fun q : Space N × ℝ => F' i q.1 + q.2 • (F i q.1 - F' i q.1)) (x, t) :=
      (sF'x.comp (x, t) contDiffAt_fst).add (contDiffAt_snd.smul
        ((sFx.comp (x, t) contDiffAt_fst).sub (sF'x.comp (x, t) contDiffAt_fst)))
    exact inner.continuousAt.eventually_mem (Vopen.mem_nhds (segV t ht))
  have near : ∀ᶠ y in 𝓝 x, (ContDiffAt ℝ (order + 1 : ℕ) (F i) y ∧
      ContDiffAt ℝ (order + 1 : ℕ) (F' i) y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F' i y + t • (F i y - F' i y) ∈ Vg :=
    ((sFx.eventually (natCast_ne_infty _)).and (sF'x.eventually (natCast_ne_infty _))).and tube
  obtain ⟨S, hS, Sopen, xS⟩ := _root_.mem_nhds_iff.1 near
  have sF : ∀ y ∈ S, ContDiffAt ℝ (order + 1 : ℕ) (F i) y := fun y hy => (hS hy).1.1
  have sF' : ∀ y ∈ S, ContDiffAt ℝ (order + 1 : ℕ) (F' i) y := fun y hy => (hS hy).1.2
  have seg : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, F' i y + t • (F i y - F' i y) ∈ Vg :=
    fun y hy => (hS hy).2
  -- the integrated derivative
  let Ψ : Space N × ℝ → (Space M →L[ℝ] ℝ) :=
    fun q => fderiv ℝ (g i) (F' i q.1 + q.2 • (F i q.1 - F' i q.1))
  have hΨ : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (order + 1 : ℕ) Ψ (y, t) := by
    intro y hy t ht
    have inner : ContDiffAt ℝ (order + 1 : ℕ)
        (fun q : Space N × ℝ => F' i q.1 + q.2 • (F i q.1 - F' i q.1)) (y, t) :=
      ((sF' y hy).comp (y, t) contDiffAt_fst).add (contDiffAt_snd.smul
        (((sF y hy).comp (y, t) contDiffAt_fst).sub ((sF' y hy).comp (y, t) contDiffAt_fst)))
    have gy : ContDiffAt ℝ (order + 2 : ℕ) (g i) (F' i y + t • (F i y - F' i y)) := seg y hy t ht
    exact (gy.fderiv_right (m := ((order + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_rfl)).comp (y, t) inner
  let H : Space N → (Space M →L[ℝ] ℝ) := fun y => ∫ t in (0 : ℝ)..1, Ψ (y, t)
  have smoothH : ContDiffOn ℝ order H S :=
    (ParamIntegral.integral_smooth order Sopen Ψ hΨ).1
  let δ : Space N → Space M := fun y => F i y - F' i y
  have smoothδ : ContDiffOn ℝ order δ S := fun y hy =>
    (((sF y hy).sub (sF' y hy)).of_le (by exact_mod_cast Nat.le_succ order)).contDiffWithinAt
  have ident : ∀ y ∈ S, g i (F i y) - g i (F' i y) = B' (H y) (δ y) := by
    intro y hy
    have h1 : ∀ p ∈ Vg, ContDiffAt ℝ 1 (g i) p := fun p hp =>
      (show ContDiffAt ℝ (order + 2 : ℕ) (g i) p from hp).of_le
        (by exact_mod_cast Nat.le_add_left 1 (order + 1))
    exact sub_eq_integral_fderiv h1 (seg y hy)
  have ev : (fun y => g i (F i y) - g i (F' i y)) =ᶠ[𝓝 x] fun y => B' (H y) (δ y) := by
    filter_upwards [Sopen.mem_nhds xS] with y hy using ident y hy
  have gat : ContDiffAt ℝ (order + 1 : ℕ) (g i) (F i x) :=
    (eg _ Fx).1.of_le (by exact_mod_cast Nat.le_succ (order + 1))
  have gat' : ContDiffAt ℝ (order + 1 : ℕ) (g i) (F' i x) :=
    (eg _ F'x).1.of_le (by exact_mod_cast Nat.le_succ (order + 1))
  have gF : ContDiffAt ℝ order (fun y => g i (F i y)) x :=
    (gat.comp x sFx).of_le (by exact_mod_cast Nat.le_succ order)
  have gF' : ContDiffAt ℝ order (fun y => g i (F' i y)) x :=
    (gat'.comp x sF'x).of_le (by exact_mod_cast Nat.le_succ order)
  -- bounds for the displacement
  have hρB : 0 < ρ i ^ B := pow_pos hρ B
  have hρg : 0 < ρ i ^ Bg := pow_pos hρ Bg
  have ρB1 : ρ i ^ B ≤ 1 := pow_le_one₀ hρ.le hu.2
  have ρA1 : ρ i ^ A ≤ 1 := pow_le_one₀ hρ.le hu.2
  have boundδ : ∀ m ≤ order, ‖iteratedFDeriv ℝ m δ x‖ ≤ K * ρ i ^ A := by
    intro m hm
    have sδ : ContDiffAt ℝ m δ x :=
      (sFx.sub sF'x).of_le (by exact_mod_cast hm.trans (Nat.le_succ order))
    exact norm_iteratedFDeriv_pi_le sδ (by positivity) fun l =>
      (e₁ x x₁ l).2.2 m (hm.trans (Nat.le_succ order))
  let D : ℝ := (1 + G + K) / ρ i ^ B
  have D1 : 1 ≤ D := by
    rw [le_div_iff₀ hρB]
    nlinarith
  have boundΛ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, 1 ≤ k → k ≤ order →
      ‖iteratedFDeriv ℝ k (fun y => F' i y + t • (F i y - F' i y)) x‖ ≤ D ^ k := by
    intro t ht k hk1 hk
    have kle : (k : WithTop ℕ∞) ≤ ((order + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast hk.trans (Nat.le_succ order)
    have sΛ : ContDiffAt ℝ k (fun y => F' i y + t • (F i y - F' i y)) x :=
      (sF'x.add ((sFx.sub sF'x).const_smul t)).of_le kle
    refine (norm_iteratedFDeriv_pi_le sΛ (by positivity) fun l => ?_).trans
      (le_self_pow₀ D1 (by omega))
    have c1 : ContDiffAt ℝ k (fun y => F' i y l) x := (e₁ x x₁ l).2.1.of_le kle
    have c2 : ContDiffAt ℝ k (fun y => F i y l - F' i y l) x :=
      ((e₁ x x₁ l).1.sub (e₁ x x₁ l).2.1).of_le kle
    have eq : (fun y => (F' i y + t • (F i y - F' i y)) l) =
        (fun y => F' i y l) + t • (fun y => F i y l - F' i y l) := by
      funext y
      simp [smul_eq_mul]
    have c3 : ContDiffAt ℝ k (t • fun y => F i y l - F' i y l) x := c2.const_smul t
    rw [eq, iteratedFDeriv_add_apply c1 c3, iteratedFDeriv_const_smul_apply c2]
    have g1 := (e₂ x x₂ l).2 k hk
    have d1 := (e₁ x x₁ l).2.2 k (hk.trans (Nat.le_succ order))
    have ht' : |t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have kA : K * ρ i ^ A ≤ K / ρ i ^ B := by
      rw [le_div_iff₀ hρB]
      calc K * ρ i ^ A * ρ i ^ B ≤ K * 1 * 1 := by gcongr
        _ = K := by ring
    have gB : ‖iteratedFDeriv ℝ k (fun y => F' i y l) x‖ ≤ G / ρ i ^ B := by
      rw [le_div_iff₀ hρB]
      exact g1
    calc ‖iteratedFDeriv ℝ k (fun y => F' i y l) x +
          t • iteratedFDeriv ℝ k (fun y => F i y l - F' i y l) x‖
        ≤ ‖iteratedFDeriv ℝ k (fun y => F' i y l) x‖ +
            |t| * ‖iteratedFDeriv ℝ k (fun y => F i y l - F' i y l) x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ G / ρ i ^ B + 1 * (K / ρ i ^ B) := by
          gcongr
          exact d1.trans kA
      _ ≤ D := by
          simp only [D]
          rw [one_mul, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hρB.le
  have boundH : ∀ m ≤ order, ‖iteratedFDeriv ℝ m H x‖ * ρ i ^ (order * B + Bg) ≤ Ĝ + 1 := by
    intro m hm
    have hΨm : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) Ψ (y, t) :=
      fun y hy t ht => (hΨ y hy t ht).of_le (by exact_mod_cast Nat.succ_le_succ hm)
    have bound : ‖iteratedFDeriv ℝ m H x‖ ≤ m ! * (Kg / ρ i ^ Bg) * D ^ m := by
      refine ParamIntegral.norm_iteratedFDeriv_integral_le Sopen hΨm xS fun t ht => ?_
      have gp : ContDiffAt ℝ (order + 2 : ℕ) (g i) (F' i x + t • (F i x - F' i x)) :=
        (eg _ (segx t ht)).1
      have hG' : ContDiffAt ℝ m (fderiv ℝ (g i)) (F' i x + t • (F i x - F' i x)) :=
        gp.fderiv_right (m := ((m : ℕ) : WithTop ℕ∞)) (by exact_mod_cast Nat.succ_le_succ (hm.trans (Nat.le_succ order)))
      have hΛ : ContDiffAt ℝ m (fun y => F' i y + t • (F i y - F' i y)) x :=
        (sF'x.add ((sFx.sub sF'x).const_smul t)).of_le
          (by exact_mod_cast hm.trans (Nat.le_succ order))
      exact norm_iteratedFDeriv_comp_le_at (G := fderiv ℝ (g i))
        (Φ := fun y => F' i y + t • (F i y - F' i y)) hG' hΛ
        (fun k hk => by
          rw [norm_iteratedFDeriv_fderiv, le_div_iff₀ hρg]
          exact (eg _ (segx t ht)).2 (k + 1) (by omega))
        (fun k hk1 hk => boundΛ t ht k hk1 (hk.trans hm))
    have pow_le : D ^ m * ρ i ^ (order * B) ≤ (1 + G + K) ^ m := by
      have e : D ^ m = (1 + G + K) ^ m / ρ i ^ (B * m) := by
        simp only [D]
        rw [div_pow, ← pow_mul]
      rw [e, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ _)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hu.2 ?_) (by positivity)
      rw [Nat.mul_comm order B]
      exact Nat.mul_le_mul_left B hm
    calc ‖iteratedFDeriv ℝ m H x‖ * ρ i ^ (order * B + Bg)
        ≤ m ! * (Kg / ρ i ^ Bg) * D ^ m * ρ i ^ (order * B + Bg) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hρ.le _)
      _ = m ! * Kg * (D ^ m * ρ i ^ (order * B)) * (ρ i ^ Bg / ρ i ^ Bg) := by
          rw [pow_add]; ring
      _ = m ! * Kg * (D ^ m * ρ i ^ (order * B)) := by rw [div_self hρg.ne', mul_one]
      _ ≤ m ! * Kg * (1 + G + K) ^ m := mul_le_mul_of_nonneg_left pow_le (by positivity)
      _ ≤ (order)! * Kg * (1 + G + K) ^ order :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hm) hKg.le)
            (pow_le_pow_right₀ (by linarith) hm) (by positivity) (by positivity)
      _ ≤ Ĝ + 1 := by simp only [Ĝ]; linarith
  -- the bilinear Leibniz bound
  refine ⟨gF, gF', fun j hj => ?_⟩
  rw [(ev.iteratedFDeriv ℝ j).self_of_nhds]
  have bil := B'.norm_iteratedFDerivWithin_le_of_bilinear (f := H) (g := δ)
    (N := (order : WithTop ℕ∞)) smoothH smoothδ Sopen.uniqueDiffOn xS (n := j)
    (by exact_mod_cast hj)
  have e0 : iteratedFDerivWithin ℝ j (fun y => B' (H y) (δ y)) S x =
      iteratedFDeriv ℝ j (fun y => B' (H y) (δ y)) x := iteratedFDerivWithin_of_isOpen j Sopen xS
  have eH : ∀ m, iteratedFDerivWithin ℝ m H S x = iteratedFDeriv ℝ m H x := fun m =>
    iteratedFDerivWithin_of_isOpen m Sopen xS
  have eδ : ∀ m, iteratedFDerivWithin ℝ m δ S x = iteratedFDeriv ℝ m δ x := fun m =>
    iteratedFDerivWithin_of_isOpen m Sopen xS
  rw [e0] at bil
  simp only [eH, eδ] at bil
  have lb := leibniz_grow_small' (v := H) (u := δ) (x := x) (n := j) (K := K) (G := Ĝ + 1)
    (A := A) (B := order * B + Bg) hρ le (fun m hm => boundH m (hm.trans hj))
    (fun m hm => boundδ m (hm.trans hj)) hK.le
  have two : (2 : ℝ) ^ j ≤ 2 ^ order := pow_le_pow_right₀ (by norm_num) hj
  have rA : 0 ≤ ρ i ^ (A - (order * B + Bg)) := pow_nonneg hρ.le _
  calc ‖iteratedFDeriv ℝ j (fun y => B' (H y) (δ y)) x‖
      ≤ ‖B'‖ * (2 ^ j * (K * (Ĝ + 1)) * ρ i ^ (A - (order * B + Bg))) :=
        bil.trans (mul_le_mul_of_nonneg_left lb (norm_nonneg _))
    _ ≤ (‖B'‖ + 1) * (2 ^ order * (K * (Ĝ + 1)) * ρ i ^ (A - (order * B + Bg))) := by
        gcongr
        linarith
    _ = (‖B'‖ + 1) * 2 ^ order * (K * (Ĝ + 1)) * ρ i ^ (A - (order * B + Bg)) := by ring

end NearIn

#print axioms isOpen_contDiffAt
#print axioms NearIn.comp_family

end Hilbert16.CleanRoom
