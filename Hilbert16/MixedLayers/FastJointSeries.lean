import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastSeries
/-!
# Joint fast/fiber series

A fast series is a joint fast/fiber series independent of the fiber variable;
the fiber slices of a joint series are fast series. The layer derivation acts on
the fast part, the Euler derivation `u ∂_u` on the fiber variable, and a fiber
change `T(u)` with zero constant term is substituted into the state variable of
a lifted state series.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

/-- A fast series viewed as a joint series independent of the fiber variable. -/
def liftF (s : FastSeries n) : FastSeries (n + 1) :=
  ser fun ν => if ν (Fin.last n) = 0 then cf s (fun i => ν (Fin.castAdd 1 i)) else 0

/-- The fiber-degree `m` slice of a joint series. -/
def slice (m : ℕ) (s : FastSeries (n + 1)) : FastSeries n :=
  ser fun κ => cf s (Fin.append κ (fun _ : Fin 1 => m))

/-- The weight of the Euler derivation `u ∂_u` in the fiber variable. -/
def lastW : (Fin (n + 1) → ℕ) → ℂ := fun ν => (ν (Fin.last n) : ℂ)

/-- A state series with fast coefficients viewed with joint coefficients. -/
def liftS (f : StateSeries n) : StateSeries (n + 1) :=
  PowerSeries.mk fun j => liftF (PowerSeries.coeff j f)

/-- Joint indices with fast part in `J` and fiber degree at most `M`. -/
def fiberSet (J : Set (Fin n → ℕ)) (M : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {ν | (fun i => ν (Fin.castAdd 1 i)) ∈ J ∧ ν (Fin.last n) ≤ M}

/-- The fiber part `Σ_{1 ≤ l ≤ k} T_l u^l` of a joint series, as a polynomial in `u`. -/
def fiberPoly (T : FastSeries (n + 1)) (k : ℕ) : Polynomial (FastSeries n) :=
  ∑ l ∈ Finset.Icc 1 k, Polynomial.monomial l (slice l T)

/-- The normalized `i`-th derivative `f^{(i)} / i!` of a state series. -/
def taylorShift (i : ℕ) (f : StateSeries n) : StateSeries n :=
  PowerSeries.mk fun j => ((Nat.choose (j + i) i : ℕ) : FastSeries n) * PowerSeries.coeff (j + i) f

/-- The joint series `φ + Σ_{k ≥ 1} t_k u^k` of a graph and a family of fibers. -/
def fiberSer (φ : (Fin n → ℕ) → ℂ) (t : ℕ → (Fin n → ℕ) → ℂ) : FastSeries (n + 1) :=
  ser fun ν => if ν (Fin.last n) = 0 then φ (fun i => ν (Fin.castAdd 1 i))
    else t (ν (Fin.last n)) (fun i => ν (Fin.castAdd 1 i))

theorem append_castAdd (κ : Fin n → ℕ) (m : ℕ) :
    (fun i => Fin.append κ (fun _ : Fin 1 => m) (Fin.castAdd 1 i)) = κ := by
  funext i
  simp [Fin.append_left]

theorem append_last (κ : Fin n → ℕ) (m : ℕ) :
    Fin.append κ (fun _ : Fin 1 => m) (Fin.last n) = m := by
  rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right]

theorem append_front_last (ν : Fin (n + 1) → ℕ) :
    Fin.append (fun i => ν (Fin.castAdd 1 i)) (fun _ : Fin 1 => ν (Fin.last n)) = ν := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · rw [Fin.append_right]
    congr 1
    ext
    simp [Fin.subsingleton_one.elim j 0]

theorem cf_slice (m : ℕ) (s : FastSeries (n + 1)) (κ : Fin n → ℕ) :
    cf (slice m s) κ = cf s (Fin.append κ (fun _ : Fin 1 => m)) := cf_ser _ _

theorem cf_liftF (s : FastSeries n) (ν : Fin (n + 1) → ℕ) :
    cf (liftF s) ν = if ν (Fin.last n) = 0 then cf s (fun i => ν (Fin.castAdd 1 i)) else 0 :=
  cf_ser _ _

theorem cf_add' (s t : FastSeries n) (μ : Fin n → ℕ) : cf (s + t) μ = cf s μ + cf t μ := by
  simp [cf]

theorem cf_sub' (s t : FastSeries n) (μ : Fin n → ℕ) : cf (s - t) μ = cf s μ - cf t μ := by
  simp [cf]

theorem cf_C_mul (a : ℂ) (s : FastSeries n) (μ : Fin n → ℕ) :
    cf (MvPowerSeries.C a * s) μ = a * cf s μ := by
  simp [cf, MvPowerSeries.coeff_C_mul]

theorem slice_add (m : ℕ) (s t : FastSeries (n + 1)) : slice m (s + t) = slice m s + slice m t :=
  ser_ext fun κ => by rw [cf_add', cf_slice, cf_slice, cf_slice, cf_add']

theorem slice_sub (m : ℕ) (s t : FastSeries (n + 1)) : slice m (s - t) = slice m s - slice m t :=
  ser_ext fun κ => by rw [cf_sub', cf_slice, cf_slice, cf_slice, cf_sub']

theorem slice_wderiv_front (w : (Fin n → ℕ) → ℂ) (m : ℕ) (s : FastSeries (n + 1)) :
    slice m (wderiv (frontWeight w) s) = wderiv w (slice m s) :=
  ser_ext fun κ => by
    rw [cf_slice, cf_wderiv, cf_wderiv, cf_slice, frontWeight, append_castAdd]

theorem slice_wderiv_last (m : ℕ) (s : FastSeries (n + 1)) :
    slice m (wderiv lastW s) = MvPowerSeries.C (m : ℂ) * slice m s :=
  ser_ext fun κ => by
    rw [cf_slice, cf_wderiv, cf_C_mul, cf_slice, lastW, append_last]

theorem wderiv_front_liftF (w : (Fin n → ℕ) → ℂ) (s : FastSeries n) :
    wderiv (frontWeight w) (liftF s) = liftF (wderiv w s) :=
  ser_ext fun ν => by
    rw [cf_wderiv, cf_liftF, cf_liftF, cf_wderiv, frontWeight]
    split_ifs <;> simp

theorem wderiv_last_liftF (s : FastSeries n) : wderiv lastW (liftF s) = 0 :=
  ser_ext fun ν => by
    rw [cf_wderiv, cf_liftF, lastW]
    split_ifs with h
    · simp [h, cf]
    · simp [cf]

theorem fiberSet_isLowerSet {J : Set (Fin n → ℕ)} (hJ : IsLowerSet J) (M : ℕ) :
    IsLowerSet (fiberSet J M) := by
  intro a b hba ha
  exact ⟨hJ (fun i => hba _) ha.1, le_trans (hba _) ha.2⟩

theorem append_mem_fiberSet {J : Set (Fin n → ℕ)} {M m : ℕ} {κ : Fin n → ℕ} (hκ : κ ∈ J)
    (hm : m ≤ M) : Fin.append κ (fun _ : Fin 1 => m) ∈ fiberSet J M := by
  refine ⟨?_, ?_⟩
  · rw [append_castAdd]
    exact hκ
  · rw [append_last]
    exact hm

theorem AgreeOn.slice {J : Set (Fin n → ℕ)} {M m : ℕ} {s t : FastSeries (n + 1)}
    (h : AgreeOn (fiberSet J M) s t) (hm : m ≤ M) : AgreeOn J (slice m s) (slice m t) :=
  fun κ hκ => by rw [cf_slice, cf_slice]; exact h _ (append_mem_fiberSet hκ hm)

theorem AgreeOn.liftF {J : Set (Fin n → ℕ)} {s t : FastSeries n} (h : AgreeOn J s t) (M : ℕ) :
    AgreeOn (fiberSet J M) (liftF s) (liftF t) := fun ν hν => by
  rw [cf_liftF, cf_liftF]
  split_ifs
  · exact h _ hν.1
  · rfl

theorem coeff_liftS (f : StateSeries n) (j : ℕ) :
    PowerSeries.coeff j (liftS f) = liftF (PowerSeries.coeff j f) := by
  simp [liftS]

theorem liftF_add (s t : FastSeries n) : liftF (s + t) = liftF s + liftF t :=
  ser_ext fun ν => by
    rw [cf_add', cf_liftF, cf_liftF, cf_liftF, cf_add']
    split_ifs <;> simp

theorem liftF_sub (s t : FastSeries n) : liftF (s - t) = liftF s - liftF t :=
  ser_ext fun ν => by
    rw [cf_sub', cf_liftF, cf_liftF, cf_liftF, cf_sub']
    split_ifs <;> simp

theorem vwderiv_front_liftS (w : (Fin n → ℕ) → ℂ) (f : StateSeries n) :
    vwderiv (frontWeight w) (liftS f) = liftS (vwderiv w f) := by
  ext j : 1
  simp [vwderiv, liftS, wderiv_front_liftF]

theorem vwderiv_last_liftS (f : StateSeries n) : vwderiv lastW (liftS f) = 0 := by
  ext j : 1
  simp [vwderiv, liftS, wderiv_last_liftF]

theorem AgreeOn.liftS_coeff {J : Set (Fin n → ℕ)} {f g : StateSeries n}
    (h : ∀ j, AgreeOn J (PowerSeries.coeff j f) (PowerSeries.coeff j g)) (M : ℕ) (j : ℕ) :
    AgreeOn (fiberSet J M) (PowerSeries.coeff j (liftS f)) (PowerSeries.coeff j (liftS g)) := by
  rw [coeff_liftS, coeff_liftS]
  exact (h j).liftF M

theorem slice_fiberSer (φ : (Fin n → ℕ) → ℂ) (t : ℕ → (Fin n → ℕ) → ℂ) (k : ℕ) :
    slice k (fiberSer φ t) = if k = 0 then ser φ else ser (t k) :=
  ser_ext fun κ => by
    rw [cf_slice, fiberSer, cf_ser, append_last, append_castAdd]
    split_ifs <;> rw [cf_ser]

theorem constantCoeff_fiberSer {φ : (Fin n → ℕ) → ℂ} (hφ : φ 0 = 0) (t : ℕ → (Fin n → ℕ) → ℂ) :
    MvPowerSeries.constantCoeff (fiberSer φ t) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h0 : (fun _ : Fin n => (0 : ℕ)) = 0 := rfl
  simpa [fiberSer, ser, MvPowerSeries.coeff_apply, h0] using hφ

theorem taylorShift_zero (f : StateSeries n) : taylorShift 0 f = f := by
  ext j : 1
  simp [taylorShift]

theorem taylorShift_one (f : StateSeries n) : taylorShift 1 f = PowerSeries.derivative f := by
  ext j : 1
  rw [taylorShift, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, mul_comm]
  congr 1
  simp

end Hilbert16.MixedLayers
