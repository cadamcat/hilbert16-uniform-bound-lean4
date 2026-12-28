import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Differentiated Taylor control of exponential ordinary probes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Set

private theorem iteratedDeriv_affineExp (b c a t : ℂ) (p : ℕ) (positive : 0 < p) :
    iteratedDeriv p (fun z : ℂ => b + c * Complex.exp (a * (z - t))) =
      fun z => c * a ^ p * Complex.exp (a * (z - t)) := by
  have expDeriv (d z : ℂ) :
      HasDerivAt (fun w : ℂ => d * Complex.exp (a * (w - t)))
        (d * (a * Complex.exp (a * (z - t)))) z := by
    have affine : HasDerivAt (fun w : ℂ => a * (w - t)) a z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).sub_const t).const_mul a
    simpa only [mul_comm (Complex.exp (a * (z - t))) a] using affine.cexp.const_mul d
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  clear positive
  induction p with
  | zero =>
    funext z
    rw [iteratedDeriv_one, ((expDeriv c z).const_add b).deriv, pow_one, mul_assoc]
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    change deriv (fun w : ℂ => (c * a ^ (p + 1)) * Complex.exp (a * (w - t))) z =
      c * a ^ ((p + 1) + 1) * Complex.exp (a * (z - t))
    rw [(expDeriv (c * a ^ (p + 1)) z).deriv, pow_succ a (p + 1)]
    ring

/-- The prescribed ordinary strip contains the vertical segment from each
room point to the real ray. -/
theorem OrdinaryRoomStripData.verticalSegment {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (S : OrdinaryRoomStripData T) {sign : Bool} {band : Fin m} {u v : ℝ}
    (inside : (u : ℂ) + Complex.I * v ∈ (T.geometry.room sign band).domain) :
    ∀ t ∈ Icc (0 : ℝ) 1, (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ T.ordinary.domain := by
  intro t ht
  have start : T.workingAnchor - R.backstep < u := by
    simpa using T.cut_lt_re_of_mem_room inside
  have width : |v| < T.ordinary.halfWidth := by simpa using S.width sign band _ inside
  refine S.forward _ ?_ ?_ ?_
  · rw [T.geometry_backstep]
    simpa using start
  · simpa using start.le
  · have im : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
    rw [im, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg v) ht.2).trans_lt width

/-- Exponential probes pay every fixed differentiated comparison with their
common rate, displacement and exponent bounds. -/
theorem OrdinaryDerivativeTaylor.of_exponentialOnRooms {m n N : ℕ}
    {b : Space n} {ι : Type}
    (ordinary : ι → OrdinaryTest n b N) (room : ι → Bool → Fin m → Set ℂ)
    (δ center : ι → ℝ) (offset : ι → Space n) (D B L : ℝ) (hB : 0 ≤ B)
    (rate : ∀ i, 0 ≤ δ i ∧ δ i ≤ D) (size : ∀ i j, |offset i j| ≤ B)
    (exponent : ∀ i z, z ∈ (ordinary i).domain → -(δ i) * (z.re - center i) ≤ L)
    (value : ∀ i z j, (ordinary i).value z j =
      (b j : ℂ) + (offset i j : ℂ) * Complex.exp (-(δ i : ℂ) * (z - (center i : ℂ))))
    (segment : ∀ i sign band (u v : ℝ), (u : ℂ) + Complex.I * v ∈ room i sign band →
      ∀ t ∈ Icc (0 : ℝ) 1, (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ (ordinary i).domain)
    (M : ℕ) : OrdinaryDerivativeTaylor ordinary room M := by
  let maxRate := max 1 D
  have rateOne : 1 ≤ maxRate := le_max_left _ _
  apply OrdinaryDerivativeTaylor.of_complexJets _ _ M (B * maxRate ^ (max 1 M + 1) * Real.exp L)
    (by positivity)
  · exact segment
  · intro i j p positive order z inside
    rw [show (fun w => (ordinary i).value w j) = fun w =>
      (b j : ℂ) + (offset i j : ℂ) * Complex.exp (-(δ i : ℂ) * (w - (center i : ℂ)))
      from funext fun w => value i w j, iteratedDeriv_affineExp _ _ _ _ _ positive]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rate i).1, Complex.norm_exp]
    have power : δ i ^ p ≤ maxRate ^ (max 1 M + 1) :=
      (pow_le_pow_left₀ (rate i).1 ((rate i).2.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ rateOne order)
    have expBound : Real.exp ((-(δ i : ℂ) * (z - (center i : ℂ))).re) ≤ Real.exp L := by
      apply Real.exp_le_exp.mpr
      simpa [Complex.mul_re, neg_mul] using exponent i z inside
    exact mul_le_mul (mul_le_mul (size i j) power (pow_nonneg (rate i).1 _) hB)
      expBound (Real.exp_pos _).le (by positivity)

theorem OrdinaryDerivativeTaylor.of_exponential {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (tests : ι → PacketTest F n b R) (strips : ∀ i, OrdinaryRoomStripData (tests i))
    (δ center : ι → ℝ) (offset : ι → Space n) (D B L : ℝ) (hB : 0 ≤ B)
    (rate : ∀ i, 0 ≤ δ i ∧ δ i ≤ D) (size : ∀ i j, |offset i j| ≤ B)
    (exponent : ∀ i z, z ∈ (tests i).ordinary.domain → -(δ i) * (z.re - center i) ≤ L)
    (value : ∀ i z j, (tests i).ordinary.value z j =
      (b j : ℂ) + (offset i j : ℂ) * Complex.exp (-(δ i : ℂ) * (z - (center i : ℂ))))
    (M : ℕ) : OrdinaryDerivativeTaylor (fun i => (tests i).ordinary)
      (fun i s j => ((tests i).geometry.room s j).domain) M :=
  OrdinaryDerivativeTaylor.of_exponentialOnRooms (fun i => (tests i).ordinary)
    (fun i s j => ((tests i).geometry.room s j).domain) δ center offset D B L hB rate size exponent value
    (fun i _ _ _ _ inside => (strips i).verticalSegment inside) M

#print axioms OrdinaryDerivativeTaylor.of_exponentialOnRooms
#print axioms OrdinaryDerivativeTaylor.of_exponential

end Hilbert16.Blueprint
