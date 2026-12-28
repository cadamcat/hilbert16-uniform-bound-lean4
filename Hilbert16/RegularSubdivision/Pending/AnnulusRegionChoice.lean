import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableImages
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.TerminalModels.BoxDataChoice
/-! # Regular annulus data from definable data on the piece

Proof sketch:
1. `Π := (fun x i => x (Fin.castAdd 2 i)) '' P.region` is definable
   (`GloballySubanalytic.image_of_coordinatewise`). A function `f` with
   `x ↦ f (p x)` definable on `P.region` is definable on `Π` (its graph over `Π` is
   the image of `P.region` under `x ↦ Fin.snoc (p x) (f (p x))`), and
   `p ↦ if p ∈ Π then f p else c` is definable on `univ` (as in the proof of
   `GloballySubanalyticOn.ite_univ`, `Preparation/DefinableReducedWritings.lean:134`).
2. `N'`: same profiles' powers, coefficients `if p ∈ Π then b_j p else 0`, factor
   `{N.factor with ordinary := fun p => if p ∈ Π then N.factor.ordinary p else
   N.factor.ordinary 0}`, amplitude `if p ∈ Π then N.amplitude p else 1`, same powers.
   Every field holds: at region points `p ∈ Π`; `normalized`/`profile_only` because
   the new factor's value at `p` is the old value at `p` or at `0`.
3. Amplitude on the region: `N.identity` and `|F - 1| < ε < 1` give
   `A p = scalar / (τ^λ * u^m * F(X))`; scalar (`ScalarIdentityPiece.actual_scalar_definable`),
   `τ^λ`, `u^m` (positive state), and `F(X)` (`TerminalModels.realValue_definable_on_ball`
   composed with `scalarProfileArguments_definable`, arguments in the ball by `N.bounds`)
   are definable on the region; use `globallySubanalyticOn_div`, `globallySubanalyticOn_eqOn`.
Source: 09-subdivision.tex:50–67,233–254.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision Classical

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The parameter projection of a piece region is definable. -/
private theorem parameter_projection_definable {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) :
    Preparation.GloballySubanalytic ((fun x i => x (Fin.castAdd 2 i)) '' P.region) := by
  have hcoord (j : Fin a) :
      Preparation.GloballySubanalyticOn P.region (fun x => x (Fin.castAdd 2 j)) :=
    Preparation.GloballySubanalyticOn.coordinate P.region_definable (Fin.castAdd 2 j)
  exact Preparation.GloballySubanalytic.image_of_coordinatewise P.region_definable
    (fun x i => x (Fin.castAdd 2 i)) hcoord

/-- A function whose pullback to the region is definable extends by a constant
to a definable function on `univ`. -/
private theorem extension_definable {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (f : Space a → ℝ)
    (hf : Preparation.GloballySubanalyticOn P.region (fun x => f (fun i => x (Fin.castAdd 2 i))))
    (c : ℝ) :
    Preparation.GloballySubanalyticOn Set.univ
      (fun p => if p ∈ (fun x i => x (Fin.castAdd 2 i)) '' P.region then f p else c) := by
  let pOf : Space (a + 2) → Space a := fun x i => x (Fin.castAdd 2 i)
  let paramReg : Set (Space a) := pOf '' P.region
  have hparamReg : Preparation.GloballySubanalytic paramReg := parameter_projection_definable P
  let G : Space (a + 2) → Space (a + 1) := fun x => Fin.snoc (pOf x) (f (pOf x))
  have hG (j : Fin (a + 1)) : Preparation.GloballySubanalyticOn P.region (fun x => G x j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [G, Fin.snoc_last] using hf
    · simpa only [G, Fin.snoc_castSucc, pOf] using
        Preparation.GloballySubanalyticOn.coordinate P.region_definable (Fin.castAdd 2 i)
  have himage : Preparation.GloballySubanalytic (G '' P.region) :=
    Preparation.GloballySubanalytic.image_of_coordinatewise P.region_definable G hG
  have hgraph_eq : G '' P.region = {z : Space (a + 1) | Fin.init z ∈ paramReg ∧ z (Fin.last a) = f (Fin.init z)} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx, by simp [G]⟩, by simp [G]⟩
    · rintro ⟨⟨x, hx, hpx⟩, hz_last⟩
      refine ⟨x, hx, ?_⟩
      dsimp only [G]
      rw [hpx, ← hz_last, Fin.snoc_init_self]
  have hS1 : Preparation.GloballySubanalytic
      {z : Space (a + 1) | Fin.init z ∈ paramReg ∧ z (Fin.last a) = f (Fin.init z)} := by
    rwa [← hgraph_eq]
  have hS2 : Preparation.GloballySubanalytic
      {z : Space (a + 1) | Fin.init z ∈ paramRegᶜ ∧ z (Fin.last a) = c} :=
    Preparation.GloballySubanalyticOn.const hparamReg.compl c
  have hS : Preparation.GloballySubanalytic
      ({z : Space (a + 1) | Fin.init z ∈ paramReg ∧ z (Fin.last a) = f (Fin.init z)} ∪
       {z : Space (a + 1) | Fin.init z ∈ paramRegᶜ ∧ z (Fin.last a) = c}) :=
    hS1.union hS2
  unfold Preparation.GloballySubanalyticOn
  change Preparation.GloballySubanalytic
    {z : Space (a + 1) | Fin.init z ∈ Set.univ ∧ z (Fin.last a) = (if Fin.init z ∈ paramReg then f (Fin.init z) else c)}
  convert hS using 1
  ext z
  simp only [mem_ofPred_eq, mem_univ, true_and, mem_union, mem_compl_iff]
  by_cases hb : Fin.init z ∈ paramReg
  · simp [hb]
  · simp [hb]

/-- The amplitude of an annulus form is definable on the piece region. -/
private theorem amplitude_region_definable {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (hε1 : ε < 1) (N : AnnulusForm P ε)
    (ho : ∀ k, Preparation.GloballySubanalyticOn P.region
      (fun x => N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hc : ∀ j, Preparation.GloballySubanalyticOn P.region
      (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))) :
    Preparation.GloballySubanalyticOn P.region
      (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i))) := by
  classical
  set k := N.factor.ordinaryCount
  set r := N.profiles.count
  let pOf : Space (a + 2) → Space a := fun x i => x (Fin.castAdd 2 i)
  let τf : Space (a + 2) → ℝ := fun x => (P.coordinate x).1
  let zf : Space (a + 2) → ℝ := fun x => (P.coordinate x).2
  let Xf : Space (a + 2) → Space r := fun x => N.profiles.value (pOf x) (τf x) (zf x)
  let args : Space (a + 2) → Space (k + r + 1) := fun x =>
    N.factor.arguments (pOf x) (Xf x) 0
  have hτ : Preparation.GloballySubanalyticOn P.region τf := by
    simpa using P.coordinate_definable 0
  have hz : Preparation.GloballySubanalyticOn P.region zf := by
    simpa using P.coordinate_definable 1
  have hτpos : ∀ x ∈ P.region, 0 ≤ τf x := fun x hx => (P.positive_clock x hx).le
  have hpow_τ : Preparation.GloballySubanalyticOn P.region
      (fun x => Real.rpow (τf x) (N.clockPower : ℝ)) :=
    globallySubanalyticOn_rpow_rat hτ hτpos N.clockPower
  have hpow_z : Preparation.GloballySubanalyticOn P.region
      (fun x => zf x ^ N.statePower) :=
    globallySubanalyticOn_zpow hz N.statePower
  have hargs (i : Fin (k + r + 1)) :
      Preparation.GloballySubanalyticOn P.region (fun x => args x i) := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa only [args, ScalarFactor.arguments, Fin.append_left] using
        scalarProfileArguments_definable P N.factor.ordinary N.profiles ho hc N.positive_state i
    · have heq : (fun x => args x (Fin.natAdd (k + r) j)) = fun _ => 0 := by
        funext x
        dsimp only [args, ScalarFactor.arguments]
        rw [Fin.append_right]
      rw [heq]
      exact Preparation.GloballySubanalyticOn.const P.region_definable 0
  have hball : MapsTo args P.region {y : Space (k + r + 1) |
      complexify y ∈ Metric.ball N.factor.center N.factor.radius} := by
    intro x hx
    exact (N.bounds x hx).2.1
  have hF : Preparation.GloballySubanalyticOn P.region
      (fun x => N.factor.value (pOf x) (Xf x) 0) := by
    have hreal := TerminalModels.realValue_definable_on_ball N.factor.field N.factor.center
      N.factor.radius_positive N.factor.larger_room
    exact hreal.comp P.region_definable args hargs hball
  have hdenom : Preparation.GloballySubanalyticOn P.region
      (fun x => Real.rpow (τf x) (N.clockPower : ℝ) * zf x ^ N.statePower *
        N.factor.value (pOf x) (Xf x) 0) :=
    globallySubanalyticOn_mul (globallySubanalyticOn_mul hpow_τ hpow_z) hF
  have hscal : Preparation.GloballySubanalyticOn P.region
      (fun x => P.scalar (pOf x) (P.coordinate x)) :=
    ScalarIdentityPiece.actual_scalar_definable P
  have hdiv := globallySubanalyticOn_div hscal hdenom
  refine globallySubanalyticOn_eqOn hdiv fun x hx => ?_
  dsimp only [pOf, τf, zf, Xf]
  have hid := N.identity x hx
  dsimp only at hid
  rw [Prod.mk.eta] at hid
  have hτpos' : 0 < (P.coordinate x).1 := P.positive_clock x hx
  have hzpos' : 0 < (P.coordinate x).2 := N.positive_state x hx
  have hrpow_ne : Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hτpos' _)
  have hzpow_ne : (P.coordinate x).2 ^ N.statePower ≠ 0 :=
    zpow_ne_zero N.statePower (ne_of_gt hzpos')
  have hF_bound := (N.bounds x hx).2.2
  have hF_ne : N.factor.value (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2) 0 ≠ 0 := by
    intro h0
    have hle : |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2) 0 - 1| < ε := by
      calc |N.factor.value _ _ 0 - 1| ≤ |N.factor.value _ _ 0 - 1| +
          |∑ j, (N.profiles.statePower j : ℝ) * _ * _| := le_add_of_nonneg_right (abs_nonneg _)
        _ < ε := hF_bound
    rw [h0, zero_sub, abs_neg, abs_one] at hle
    linarith
  have hdenom_ne : Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) *
      (P.coordinate x).2 ^ N.statePower *
      N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2) 0 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hrpow_ne hzpow_ne) hF_ne
  rw [hid]
  have hassoc : N.amplitude (fun j => x (Fin.castAdd 2 j)) *
      Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) * (P.coordinate x).2 ^ N.statePower *
      N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2) 0 =
      N.amplitude (fun j => x (Fin.castAdd 2 j)) *
        (Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) * (P.coordinate x).2 ^ N.statePower *
        N.factor.value (fun j => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (P.coordinate x).2) 0) := by
    ring
  rw [hassoc, mul_div_cancel_right₀ _ hdenom_ne]

/-- An annulus whose ordinary inputs and profile coefficients are definable on
the piece has a regular representation with the same powers: a definable
function on the piece gives one on the parameter projection, extended by a
constant elsewhere; the amplitude is the definable quotient of the actual
scalar by the definable monomial and factor value.
Source: 09-subdivision.tex:50–67,233–254. -/
theorem regular_annulus_of_regionDefinable {P : ScalarIdentityPiece A} {ε : ℝ} (hε1 : ε < 1)
    (N : AnnulusForm P ε)
    (ho : ∀ k, Preparation.GloballySubanalyticOn P.region
      (fun x => N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) k))
    (hc : ∀ j, Preparation.GloballySubanalyticOn P.region
      (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))) :
    ∃ N' : AnnulusForm P ε, N'.Regular ∧ N'.statePower = N.statePower ∧
      N'.clockPower = N.clockPower := by
  classical
  set k := N.factor.ordinaryCount
  set n := N.profiles.count
  let pOf : Space (a + 2) → Space a := fun x i => x (Fin.castAdd 2 i)
  let paramReg : Set (Space a) := pOf '' P.region
  let b' : Fin n → Space a → ℝ := fun j p =>
    if p ∈ paramReg then N.profiles.coefficient j p else 0
  let profiles' : ScalarProfiles a :=
    { count := n
      coefficient := b'
      clockPower := N.profiles.clockPower
      statePower := N.profiles.statePower
      nonconstant := N.profiles.nonconstant }
  let o' : Space a → Space k := fun p i =>
    if p ∈ paramReg then N.factor.ordinary p i else N.factor.ordinary 0 i
  let factor' : ScalarFactor a profiles'.count :=
    { ordinaryCount := k
      ordinary := o'
      center := N.factor.center
      radius := N.factor.radius
      radius_positive := N.factor.radius_positive
      field := N.factor.field
      larger_room := N.factor.larger_room }
  let α' : Space a → ℝ := fun p =>
    if p ∈ paramReg then N.amplitude p else 1
  have ho'_eq (p : Space a) (hp : p ∈ paramReg) : o' p = N.factor.ordinary p := by
    funext i
    simp [o', hp]
  have ho'_neg (p : Space a) (hp : p ∉ paramReg) : o' p = N.factor.ordinary 0 := by
    funext i
    simp [o', hp]
  have hb'_eq (p : Space a) (hp : p ∈ paramReg) (j : Fin n) : b' j p = N.profiles.coefficient j p := by
    simp [b', hp]
  have hprof_eq (p : Space a) (hp : p ∈ paramReg) (τ z : ℝ) :
      profiles'.value p τ z = N.profiles.value p τ z := by
    funext j
    change b' j p * Real.rpow τ (N.profiles.clockPower j : ℝ) * Real.rpow z (N.profiles.statePower j : ℝ) = _
    rw [hb'_eq p hp j]
    rfl
  have hargs_eq (p : Space a) (hp : p ∈ paramReg) (X : Space n) (z : ℝ) :
      factor'.arguments p X z = N.factor.arguments p X z := by
    change Fin.append (Fin.append (o' p) X) (fun _ : Fin 1 => z) = _
    rw [ho'_eq p hp]
    rfl
  have hval_eq (p : Space a) (hp : p ∈ paramReg) (X : Space n) (z : ℝ) :
      factor'.value p X z = N.factor.value p X z := by
    change factor'.field.realValue (factor'.arguments p X z) = _
    rw [hargs_eq p hp]
    rfl
  have hargs_neg (p : Space a) (hp : p ∉ paramReg) (X : Space n) (z : ℝ) :
      factor'.arguments p X z = N.factor.arguments 0 X z := by
    change Fin.append (Fin.append (o' p) X) (fun _ : Fin 1 => z) = _
    rw [ho'_neg p hp]
    rfl
  have hval_neg (p : Space a) (hp : p ∉ paramReg) (X : Space n) (z : ℝ) :
      factor'.value p X z = N.factor.value 0 X z := by
    change factor'.field.realValue (factor'.arguments p X z) = _
    rw [hargs_neg p hp]
    rfl
  let N' : AnnulusForm P ε :=
    { profiles := profiles'
      factor := factor'
      amplitude := α'
      clockPower := N.clockPower
      statePower := N.statePower
      amplitude_nonzero := fun x hx => by
        have hp : pOf x ∈ paramReg := ⟨x, hx, rfl⟩
        simp only [α', pOf, hp, ↓reduceIte]
        exact N.amplitude_nonzero x hx
      positive_state := N.positive_state
      normalized := fun p => by
        by_cases hp : p ∈ paramReg
        · rw [hval_eq p hp, N.normalized p]
        · rw [hval_neg p hp, N.normalized 0]
      profile_only := fun p X z => by
        by_cases hp : p ∈ paramReg
        · rw [hval_eq p hp, hval_eq p hp, N.profile_only p X z]
        · rw [hval_neg p hp, hval_neg p hp, N.profile_only 0 X z]
      bounds := fun x hx => by
        have hp : pOf x ∈ paramReg := ⟨x, hx, rfl⟩
        have hprof := hprof_eq (pOf x) hp (P.coordinate x).1 (P.coordinate x).2
        have hargs := hargs_eq (pOf x) hp (N.profiles.value (pOf x) (P.coordinate x).1 (P.coordinate x).2) 0
        have hval := hval_eq (pOf x) hp (N.profiles.value (pOf x) (P.coordinate x).1 (P.coordinate x).2) 0
        have hfunc : (fun Y => factor'.value (pOf x) Y 0) = (fun Y => N.factor.value (pOf x) Y 0) := by
          funext Y
          exact hval_eq (pOf x) hp Y 0
        have hNbounds := N.bounds x hx
        dsimp only at hNbounds ⊢
        rw [hprof]
        refine ⟨hNbounds.1, ?_, ?_⟩
        · rw [hargs]
          exact hNbounds.2.1
        · rw [hval, hfunc]
          exact hNbounds.2.2
      identity := fun x hx => by
        have hp : pOf x ∈ paramReg := ⟨x, hx, rfl⟩
        have hprof := hprof_eq (pOf x) hp (P.coordinate x).1 (P.coordinate x).2
        have hval := hval_eq (pOf x) hp (profiles'.value (pOf x) (P.coordinate x).1 (P.coordinate x).2) 0
        dsimp only
        rw [hprof] at hval
        simp only [α', pOf, hp, ↓reduceIte, hprof, hval]
        exact N.identity x hx }
  refine ⟨N', ⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · intro k_idx
    exact extension_definable P (fun p => N.factor.ordinary p k_idx) (ho k_idx) (N.factor.ordinary 0 k_idx)
  · intro j_idx
    exact extension_definable P (fun p => N.profiles.coefficient j_idx p) (hc j_idx) 0
  · have hamp := amplitude_region_definable hε1 N ho hc
    exact extension_definable P N.amplitude hamp 1

end Hilbert16.RegularSubdivision
