import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Path
/-! # Vertical drift of tests extended by rational passive paths -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Equal paths and a heterogeneous equality of their geometries give equal room families. -/
private theorem room_eq_of_path_heq {P P' : FreePath F} (hP : P' = P)
    (g : AngularGeometry P') (g' : AngularGeometry P) (h : HEq g g') :
    g.room = g'.room := by
  subst hP
  exact congrArg AngularGeometry.room (eq_of_heq h)

/-- The coordinates of a passive path beyond the old ones differ from the real reference by the
linear part applied to the old difference, plus the offset times the pole factor difference. -/
private theorem passive_coordinate_sub (v : ℂ → ComplexSpace n) (R : ℝ → Space n)
    (r : Space q) (D : PassiveDatum n q) (z : ℂ) (a : Fin q) :
    passivePath b r D v z a - ((passivePathReal b r D R z.re a : ℝ) : ℂ) =
      ∑ k, ((D.linear a k : ℝ) : ℂ) * (v z k - ((R z.re k : ℝ) : ℂ)) +
        ((D.offset a : ℝ) : ℂ) *
          ((((D.anchor - D.pole : ℝ)) : ℂ) / (z - (D.pole : ℂ)) -
            (((D.anchor - D.pole : ℝ)) : ℂ) / ((z.re - D.pole : ℝ) : ℂ)) := by
  unfold passivePath passivePathReal
  push_cast
  have hs : ∑ k, ((D.linear a k : ℝ) : ℂ) * (v z k - (b k : ℂ)) -
      ∑ k, ((D.linear a k : ℝ) : ℂ) * (((R z.re k : ℝ)) - (b k : ℂ)) =
        ∑ k, ((D.linear a k : ℝ) : ℂ) * (v z k - ((R z.re k : ℝ) : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  linear_combination hs

/-- The pole factor `(a - p) / (z - p)` differs from `(a - p) / (Re z - p)` by at most
`c * |Im z|`, when `Re z - p ≥ 1`, `0 ≤ a - p ≤ c (Re z - p)` and `0 ≤ c`. -/
private theorem passive_pole_difference_le {p a c : ℝ} (z : ℂ) (hc : 0 ≤ c)
    (hδ : 1 ≤ z.re - p) (ha : 0 ≤ a - p) (hac : a - p ≤ c * (z.re - p)) :
    ‖((a - p : ℝ) : ℂ) / (z - (p : ℂ)) - ((a - p : ℝ) : ℂ) / ((z.re - p : ℝ) : ℂ)‖ ≤
      c * |z.im| := by
  have hδpos : 0 < z.re - p := by linarith
  have hδc : ((z.re - p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδpos.ne'
  have hzp : z - (p : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
    linarith
  have hnorm : 1 ≤ ‖z - (p : ℂ)‖ := by
    have h1 := Complex.re_le_norm (z - (p : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith
  have hid : ((a - p : ℝ) : ℂ) / (z - (p : ℂ)) - ((a - p : ℝ) : ℂ) / ((z.re - p : ℝ) : ℂ) =
      ((a - p : ℝ) : ℂ) * ((z.re : ℂ) - z) / ((z - (p : ℂ)) * ((z.re - p : ℝ) : ℂ)) := by
    rw [div_sub_div _ _ hzp hδc]
    congr 1
    push_cast
    ring
  have himag : ‖(z.re : ℂ) - z‖ = |z.im| := by
    have h1 : (z.re : ℂ) - z = -((z.im : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [h1, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [hid, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, himag,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_pos hδpos,
    div_le_iff₀ (mul_pos (by linarith) hδpos)]
  have h1 : (a - p) * |z.im| ≤ c * (z.re - p) * |z.im| :=
    mul_le_mul_of_nonneg_right hac (abs_nonneg _)
  have h2 : c * (z.re - p) * |z.im| ≤ c * (z.re - p) * |z.im| * ‖z - (p : ℂ)‖ :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg hc hδpos.le) (abs_nonneg _)) hnorm
  have h3 : c * (z.re - p) * |z.im| * ‖z - (p : ℂ)‖ = c * |z.im| * (‖z - (p : ℂ)‖ * (z.re - p)) := by
    ring
  linarith

/- Proof sketch. Obtain `⟨C, hC⟩ := h`, put `C₁ := max 0 C` and take
`C' := C₁ * (1 + n * max 0 L₀) + c * max 0 D₀`. Fix `i sign j z` in the room of `test' i` with
`|z.im| ≤ 1`; write `x := z.re`, `y := z.im`, `v := (test i).ordinary.value`,
`ρ := (test i).ordinary.real_reference` and `e := v z - fun l => (ρ x l : ℂ)`, so `‖e‖ ≤ C₁ * |y|`
(`hC i`, after moving `z` into the room of `test i` with `hpath i` and `hgeom i`, `eq_of_heq`). By
`hvalue i z` and `hreference i x` (`Fin.append` coordinatewise, `Fin.addCases`) the new drift has
the old coordinates `e` and the passive coordinates
`∑ l, (d.linear j l : ℂ) * e l + (d.offset j : ℂ) * (a - p) * (1 / (z - p) - 1 / (x - p))`
(`passivePath`, `passivePathReal`, with `d := d i`, `a := d.anchor`, `p := d.pole`). The first sum
has norm `≤ n * ‖d.linear‖ * ‖e‖` (`norm_le_pi_norm` twice). The room start is `commonStart`
(`common_start`), so `x - p > 1` (`hpole i`), `‖z - p‖ ≥ x - p`, and
`‖1 / (z - p) - 1 / (x - p)‖ = |y| / (‖z - p‖ * (x - p)) ≤ |y| / (x - p) ^ 2`. With
`a - p ≤ c * (commonStart - p) ≤ c * (x - p)` (`hratio i`) the offset term is at most
`‖d.offset‖ * c * |y| / (x - p) ≤ D₀ * c * |y|`. Collect the sup norm (`Fin.append`,
`pi_norm_le_iff_of_nonneg`).
source: 04-calculus.tex:49–52,1089–1144 (the rational passive paths of the extension).
constants: C' = max 0 C · (1 + n · max 0 L₀) + c · max 0 D₀. -/
/-- Vertical drift passes to tests extended by rational passive paths with common linear and offset
bounds, whose poles lie at least one unit left of the common start with a common anchor ratio.
Source: 04-calculus.tex:49–52,1089–1144. -/
theorem OrdinaryRoomDrift.of_passivePath {r : Space q} {W : PacketRequest m n k b}
    {W' : PacketRequest m (n + q) k (Fin.append b r)} {ι : Type}
    {test : ι → PacketTest F n b W} (h : OrdinaryRoomDrift test)
    (test' : ι → PacketTest F (n + q) (Fin.append b r) W') (d : ι → PassiveDatum n q)
    (hpath : ∀ i, (test' i).path = (test i).path)
    (hgeom : ∀ i, HEq (test' i).geometry (test i).geometry)
    (hvalue : ∀ i z, (test' i).ordinary.value z =
      Fin.append ((test i).ordinary.value z) (passivePath b r (d i) (test i).ordinary.value z))
    (hreference : ∀ i u, (test' i).ordinary.real_reference u =
      Fin.append ((test i).ordinary.real_reference u)
        (passivePathReal b r (d i) (test i).ordinary.real_reference u))
    (hpole : ∀ i, (d i).pole + 1 ≤ (test i).geometry.commonStart)
    (c L₀ D₀ : ℝ) (hc : 0 ≤ c)
    (hratio : ∀ i, (d i).anchor - (d i).pole ≤ c * ((test i).geometry.commonStart - (d i).pole))
    (hlin : ∀ i, ‖(d i).linear‖ ≤ L₀) (hoff : ∀ i, ‖(d i).offset‖ ≤ D₀)
    (hcut : ∀ i, (test i).workingAnchor - W.backstep ≤ (test' i).workingAnchor - W'.backstep) :
    OrdinaryRoomDrift test' := by
  obtain ⟨C, hC⟩ := h
  have hroom : ∀ i, (test' i).geometry.room = (test i).geometry.room := fun i =>
    room_eq_of_path_heq (hpath i) _ _ (hgeom i)
  have hK : 0 ≤ max 0 C * (1 + n * max 0 L₀) + c * max 0 D₀ :=
    add_nonneg (mul_nonneg (le_max_left _ _) (add_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)))) (mul_nonneg hc (le_max_left _ _))
  refine ⟨max 0 C * (1 + n * max 0 L₀) + c * max 0 D₀, ?_⟩
  intro i sign j z hz hf hy
  have hz' : z ∈ ((test i).geometry.room sign j).domain := by
    rw [← hroom i]
    exact hz
  have hx : (test i).geometry.commonStart < z.re := by
    have h1 : ((test i).geometry.room sign j).start < z.re := hz'.1
    rwa [(test i).geometry.common_start sign j] at h1
  have hδ : 1 ≤ z.re - (d i).pole := by linarith [hpole i]
  have hac : (d i).anchor - (d i).pole ≤ c * (z.re - (d i).pole) :=
    (hratio i).trans (mul_le_mul_of_nonneg_left (by linarith) hc)
  have ha : 0 ≤ (d i).anchor - (d i).pole := sub_nonneg.mpr (d i).pole_lt.le
  have hE := passive_pole_difference_le z hc hδ ha hac
  have hC1 : ‖(test i).ordinary.value z - fun l => ((test i).ordinary.real_reference z.re l : ℂ)‖ ≤
      max 0 C * |z.im| :=
    (hC i sign j z hz' ((hcut i).trans hf) hy).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (abs_nonneg _))
  have hK1 : max 0 C ≤ max 0 C * (1 + n * max 0 L₀) + c * max 0 D₀ := by
    have h1 : max 0 C ≤ max 0 C * (1 + n * max 0 L₀) :=
      le_mul_of_one_le_right (le_max_left _ _)
        (by linarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (le_max_left 0 L₀)])
    linarith [mul_nonneg hc (le_max_left 0 D₀)]
  rw [hvalue i z, hreference i z.re, pi_norm_le_iff_of_nonneg (mul_nonneg hK (abs_nonneg _))]
  intro l
  refine Fin.addCases (fun a => ?_) (fun a => ?_) l
  · simp only [Pi.sub_apply, Fin.append_left]
    have h1 := norm_le_pi_norm
      ((test i).ordinary.value z - fun l => ((test i).ordinary.real_reference z.re l : ℂ)) a
    simp only [Pi.sub_apply] at h1
    exact h1.trans (hC1.trans (mul_le_mul_of_nonneg_right hK1 (abs_nonneg _)))
  · simp only [Pi.sub_apply, Fin.append_right]
    rw [passive_coordinate_sub]
    have hLk : ∀ k, ‖(d i).linear a k‖ ≤ max 0 L₀ := fun k =>
      ((norm_le_pi_norm ((d i).linear a) k).trans (norm_le_pi_norm (d i).linear a)).trans
        ((hlin i).trans (le_max_right 0 L₀))
    have hek : ∀ k, ‖(test i).ordinary.value z k -
        ((test i).ordinary.real_reference z.re k : ℂ)‖ ≤ max 0 C * |z.im| := fun k =>
      (norm_le_pi_norm
        ((test i).ordinary.value z - fun l => ((test i).ordinary.real_reference z.re l : ℂ)) k).trans
        hC1
    have hsum : ‖∑ k, (((d i).linear a k : ℝ) : ℂ) *
        ((test i).ordinary.value z k - (((test i).ordinary.real_reference z.re k : ℝ) : ℂ))‖ ≤
          (n : ℝ) * (max 0 L₀ * (max 0 C * |z.im|)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k, ‖(((d i).linear a k : ℝ) : ℂ) *
            ((test i).ordinary.value z k - (((test i).ordinary.real_reference z.re k : ℝ) : ℂ))‖
          ≤ ∑ _k : Fin n, max 0 L₀ * (max 0 C * |z.im|) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul (hLk k) (hek k) (norm_nonneg _) (le_max_left _ _)
        _ = (n : ℝ) * (max 0 L₀ * (max 0 C * |z.im|)) := by simp
    have hκ : ‖(d i).offset a‖ ≤ max 0 D₀ :=
      ((norm_le_pi_norm (d i).offset a).trans (hoff i)).trans (le_max_right _ _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real]
    have hoffs := mul_le_mul hκ hE (norm_nonneg _) (le_max_left _ _)
    have hexp : (max 0 C * (1 + n * max 0 L₀) + c * max 0 D₀) * |z.im| =
        max 0 C * |z.im| + (n : ℝ) * (max 0 L₀ * (max 0 C * |z.im|)) +
          max 0 D₀ * (c * |z.im|) := by ring
    linarith [hsum, hoffs, hexp, mul_nonneg (le_max_left 0 C) (abs_nonneg z.im)]

end Hilbert16.OrdinaryPacketPackages
