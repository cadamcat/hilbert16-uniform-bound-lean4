import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveColumns
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.SafeColumns.Columns
/-! # Real sweeps along slow real curves and their common safe columns

Finitely many real functions of the real inputs of a chart, each with a lattice (offset and positive period) and an
owner band, with the controls of `FamilyPoleSweeps.far` along every slow real curve over a tuned free path: for every
family and bound of the curve jets one constant, then for every value and speed floor a rate-gap threshold such that
on every ready interval after the common start, along every slow real curve in a compact box of the neighbourhood,
each sweep read along the curve agrees on every closed interval inside it with a twice differentiable real function
with these floors, curvature
`|x''/x'²| ≤ C/x` and speed at most `C` times the scale and rate of its owner band.

Along every slow real curve the sweeps have a common column in every interval of a fixed length (after the interval
enlarged by its length on both sides is ready): every sweep is `2δ`-safe from its lattice at the column, and on the
entering window of every active exceptional band about the column every sweep OWNED by that band is `2δ`-safe. The
detuning `δ` depends on the periods only. A sweep is not read on the windows of the other bands: there it may cross
its lattice (a sweep of the preceding band changes by a factor `(2 + D)^{±Cw}` on such a window); the source reads only
the owner's sweeps on a window (`FamilyPoleSweeps.SafeAt`, third clause).
Source: `02-flags.tex:842–917`; `03-separation.tex:149–172`; `04-calculus.tex:101–127`;
`08-mixed.tex:579–644,1285–1297`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.SafeColumns

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Finitely many real sweeps of the real inputs of a chart, with lattices and owner bands, controlled far along every
slow real curve over a tuned free path in a compact box of one neighbourhood of the ordinary point.
Source: `02-flags.tex:842–877`; `04-calculus.tex:101–127`; `08-mixed.tex:579–644,1285–1297`. -/
structure CurveSweeps (C : PacketCore Tag F n b) (σ : Type) where
  value : σ → Space (n + k) → ℝ
  owner : σ → Fin m
  offset : σ → ℝ
  period : σ → ℝ
  period_positive : ∀ c, 0 < period c
  near : Set (ComplexSpace n)
  near_open : IsOpen near
  near_mem : complexify b ∈ near
  order : ℕ
  far : ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι), order ≤ R₁.jetOrder → order ≤ R₁.taylorOrder →
    (∀ i, TunedFreeRules (A.test i).path) →
    ∀ (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near → ∀ M : ℝ, ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ X V : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (x : ℝ → Space n) (a L : ℝ),
        (A.test i).geometry.commonStart < a →
        (∀ u ∈ Icc a (a + L), H.Ready (A.test i).path u ∧ RealCurveAt C (A.test i).path x box order M u) →
        ∀ c (s t : ℝ), a < s → t < a + L →
          ∃ y : ℝ → ℝ, Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ ∀ u ∈ Icc s t,
          y u = value c (freePathInput (A.test i).path x u) ∧ X ≤ y u ∧ V ≤ deriv y u ∧
            |deriv (deriv y) u / deriv y u ^ 2| ≤ constant / y u ∧
            deriv y u ≤ constant * (A.test i).path.scale (owner c) u * (A.test i).path.rate (owner c) u

/-- A real input is `δ`-safe for a set of sweeps of a family: every sweep of the set is at distance at least `2δ`
from its lattice. -/
def CurveSweeps.SafeFor {C : PacketCore Tag F n b} {σ : Type} (S : CurveSweeps C σ) (chosen : σ → Prop) (δ : ℝ) :
    Set (Space (n + k)) :=
  {x | ∀ c, chosen c → ∀ q : ℤ, 2 * δ ≤ |S.value c x - (S.offset c + S.period c * q)|}

/-- **Common safe columns of real sweeps along slow real curves.** There is a detuning `δ₀ > 0` such that for every
`δ ≤ δ₀`, every interval length and every window constant, every family in the angular orders over the neighbourhood
has a rate-gap threshold after which every slow real curve, ready on `[a - L, a + 2L]` after the common start, has a
column `u ∈ [a, a + L]` at which every sweep is `2δ`-safe, and on the entering window of every active exceptional band
`j` about `u` (inside `[a - L, a + 2L]`) every sweep owned by `j` is `2δ`-safe.
Source: `02-flags.tex:842–917`; `03-separation.tex:149–172`; `04-calculus.tex:101–127`;
`08-mixed.tex:579–644,1285–1297`. -/
theorem CurveSweeps.exists_columns {C : PacketCore Tag F n b} {σ : Type} [Finite σ] (S : CurveSweeps C σ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, δ ≤ δ₀ → ∀ len Cw : ℝ, 0 < len → 0 ≤ Cw →
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι), S.order ≤ R₁.jetOrder → S.order ≤ R₁.taylorOrder →
        (∀ i, TunedFreeRules (A.test i).path) →
        ∀ (box : Set (ComplexSpace n)), IsCompact box → box ⊆ S.near → ∀ M : ℝ,
          ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i (x : ℝ → Space n) (a : ℝ),
            (A.test i).geometry.commonStart < a - len →
            (∀ u ∈ Icc (a - len) (a + 2 * len),
              far.Ready (A.test i).path u ∧ RealCurveAt C (A.test i).path x box S.order M u) →
            ∃ u ∈ Icc a (a + len), freePathInput (A.test i).path x u ∈ S.SafeFor (fun _ => True) δ ∧
              ∀ (j : Fin m) (hj : 0 < j.val),
                (A.test i).path.scale j u /
                    Real.rpow ((A.test i).path.referenceLog j u) ((A.test i).geometry.sidePower + 3) <
                  (A.test i).path.enteringExceptional j →
                ∀ v ∈ Icc (a - len) (a + 2 * len),
                  |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ v -
                      (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
                    Cw * Real.log (2 + (A.test i).path.enteringExceptional j) →
                  freePathInput (A.test i).path x v ∈ S.SafeFor (fun c => S.owner c = j) δ := by
  classical
  letI := Fintype.ofFinite σ
  let r := Fintype.card σ
  let e : Fin r ≃ σ := (Fintype.equivFin σ).symm
  let per : Fin r → ℝ := fun c => S.period (e c)
  let off : Fin r → ℝ := fun c => S.offset (e c)
  let own : Fin r → Fin m := fun c => S.owner (e c)
  have hper : ∀ c, 0 < per c := fun c => S.period_positive (e c)
  obtain ⟨hdet, -, -⟩ := detuning_spec per hper
  refine ⟨3 / 4 * detuning per, by positivity, fun δ hδ len Cw hlen hCw => ?_⟩
  intro n₁ b₁ R₁ ι A hjet htaylor htuned box hbox hsub M
  obtain ⟨Cst, hCst, hfarC⟩ := S.far A hjet htaylor htuned box hbox hsub M
  obtain ⟨X, V, hXV⟩ := CurveColumns.exists_common_columns A off per own hper Cst hCst hδ len Cw hlen hCw
  obtain ⟨H₁, hH₁, hfar⟩ := hfarC X V
  obtain ⟨H, hH, hHH₁, hcol⟩ := hXV H₁ hH₁
  refine ⟨H, hH, fun i x a hstart hcurve => ?_⟩
  have hbig : ∀ s ∈ Icc (a - len) (a - len + 3 * len), s ∈ Icc (a - len) (a + 2 * len) :=
    fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hready : ∀ u ∈ Icc (a - len) (a - len + 3 * len),
      H₁.Ready (A.test i).path u ∧ RealCurveAt C (A.test i).path x box S.order M u := fun u hu =>
    ⟨hHH₁ i u (hcurve u (hbig u hu)).1, (hcurve u (hbig u hu)).2⟩
  choose y hy hy' hdata using fun c : Fin r => hfar i x (a - len) (3 * len) hstart hready (e c)
    (a - len / 2) (a + 3 * len / 2) (by linarith) (by linarith)
  have hstart' : (A.test i).geometry.commonStart < a - len / 2 := by linarith
  obtain ⟨u, hu, hsafe, hwin⟩ := hcol i a y hstart'
    (fun u hu => (hcurve u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1) hy hy'
    (fun c u hu => (hdata c u hu).2)
  have hsub' : Icc a (a + len) ⊆ Icc (a - len / 2) (a + 3 * len / 2) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hagree : ∀ c s, s ∈ Icc (a - len / 2) (a + 3 * len / 2) →
      y c s = S.value (e c) (freePathInput (A.test i).path x s) := fun c s hs => (hdata c s hs).1
  refine ⟨u, hu, fun c _ q => ?_, fun j hj hactive v hv hw c hown q => ?_⟩
  · have h := hsafe (e.symm c) q
    rw [hagree _ u (hsub' hu)] at h
    simpa only [off, per, Equiv.apply_symm_apply] using h
  · have hvstart : (A.test i).geometry.commonStart < v := by linarith [hv.1]
    obtain ⟨hvI, hsafeV⟩ := hwin j hj hactive v hvstart hw (e.symm c)
      (by simpa only [own, Equiv.apply_symm_apply] using hown)
    have h := hsafeV q
    rw [hagree _ v hvI] at h
    simpa only [off, per, Equiv.apply_symm_apply] using h

#print axioms CurveSweeps.exists_columns

end Hilbert16.CleanRoom
