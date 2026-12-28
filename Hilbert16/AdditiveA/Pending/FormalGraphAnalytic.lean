import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the formal graph coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma formalRoom_isOpen (S : AdditiveASpec) (ρ₀ η₀ : ℝ) :
    IsOpen (formalRoom S ρ₀ η₀) := by
  have hslow : Continuous (fun Y : FormalPoint S =>
      ‖fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)‖) := by
    fun_prop
  have hparameter : Continuous (fun Y : FormalPoint S =>
      ‖(fun i : Fin S.ordinaryDimension =>
          Y (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖) := by
    fun_prop
  rw [formalRoom]
  exact (hslow.isOpen_preimage (Iio ρ₀) isOpen_Iio).inter
    (hparameter.isOpen_preimage (Iio η₀) isOpen_Iio)

private lemma formalCoordinate_analytic (S : AdditiveASpec)
    (i : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
    AnalyticOnNhd ℂ (fun Y : FormalPoint S => Y i) univ := by
  intro Y hY
  exact (ContinuousLinearMap.proj (R := ℂ) i).analyticAt Y

private lemma formalFieldArgs_joint_analytic (S : AdditiveASpec) :
    AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => formalFieldArgs S z.1 z.2) univ := by
  intro z hz
  apply AnalyticAt.pi
  intro i
  induction i using Fin.addCases with
  | left i =>
      induction i using Fin.addCases with
      | left i =>
          have hcoord : AnalyticAt ℂ
              (fun w : FormalPoint S × ℂ =>
                w.1 (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))) z :=
            ((ContinuousLinearMap.proj (R := ℂ)
              (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))).analyticAt z.1).comp
              analyticAt_fst
          simpa [formalFieldArgs] using hcoord
      | right i =>
          have hv : AnalyticAt ℂ (fun w : FormalPoint S × ℂ => w.2) z := analyticAt_snd
          simpa [formalFieldArgs] using hv
  | right i =>
      have hcoord : AnalyticAt ℂ
          (fun w : FormalPoint S × ℂ => w.1 (Fin.natAdd (S.slow.count + 1) i)) z :=
        ((ContinuousLinearMap.proj (R := ℂ)
          (Fin.natAdd (S.slow.count + 1) i)).analyticAt z.1).comp analyticAt_fst
      simpa [formalFieldArgs] using hcoord

private lemma formalEuler_analytic (S : AdditiveASpec) {U : Set (FormalPoint S)}
    (f : FormalPoint S → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (formalEuler S f) U := by
  have hderiv : AnalyticOnNhd ℂ (fun Y => fderiv ℂ f Y) U := hf.fderiv
  intro Y hY
  let eval : Fin (S.slow.count + 1) →
      (FormalPoint S →L[ℂ] ℂ) →L[ℂ] ℂ := fun i =>
    ContinuousLinearMap.apply ℂ ℂ (Pi.single (Fin.castAdd S.ordinaryDimension i) 1)
  let term : Fin (S.slow.count + 1) → FormalPoint S → ℂ := fun i Z =>
    (additiveSlowWeight S.slow i : ℂ) * Z (Fin.castAdd S.ordinaryDimension i) *
      eval i (fderiv ℂ f Z)
  have hsum : AnalyticAt ℂ (∑ i : Fin (S.slow.count + 1), term i) Y := by
    apply Finset.analyticAt_sum Finset.univ
    intro i hi
    have hcoordinate :=
      (formalCoordinate_analytic S (Fin.castAdd S.ordinaryDimension i)) Y (mem_univ _)
    have heval : AnalyticAt ℂ
        (fun Z => eval i (fderiv ℂ f Z)) Y :=
      ((eval i).comp_analyticOnNhd hderiv) Y hY
    change AnalyticAt ℂ (fun Z =>
      ((additiveSlowWeight S.slow i : ℂ) * Z (Fin.castAdd S.ordinaryDimension i)) *
        eval i (fderiv ℂ f Z)) Y
    exact (analyticAt_const (v := (additiveSlowWeight S.slow i : ℂ)).mul hcoordinate).mul
      heval
  have hfun : formalEuler S f = ∑ i : Fin (S.slow.count + 1), term i := by
    funext Z
    simp [formalEuler, term, eval, ContinuousLinearMap.apply_apply]
  rw [hfun]
  exact hsum

private def formalHPartial (S : AdditiveASpec)
    (f : FormalPoint S × ℂ → ℂ) : ℕ → (FormalPoint S × ℂ) → ℂ
  | 0 => f
  | n + 1 => fun z => fderiv ℂ (formalHPartial S f n) z (0, 1)

private theorem formalHPartial_analytic (S : AdditiveASpec)
    {U : Set (FormalPoint S × ℂ)} {f : FormalPoint S × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : ∀ n,
      AnalyticOnNhd ℂ (formalHPartial S f n) U := by
  intro n
  induction n with
  | zero => simpa [formalHPartial] using hf
  | succ n ih =>
      have hderiv :
          AnalyticOnNhd ℂ (fun z => fderiv ℂ (formalHPartial S f n) z) U := ih.fderiv
      exact (ContinuousLinearMap.apply ℂ ℂ ((0 : FormalPoint S), (1 : ℂ))).comp_analyticOnNhd
        hderiv

private lemma iteratedDeriv_eq_formalHPartial (S : AdditiveASpec)
    {U : Set (FormalPoint S × ℂ)} {f : FormalPoint S × ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (Y : FormalPoint S) (t : ℂ)
    (hYt : (Y, t) ∈ U) (n : ℕ) :
    iteratedDeriv n (fun h => f (Y, h)) t = formalHPartial S f n (Y, t) := by
  let V : Set ℂ := {h | (Y, h) ∈ U}
  have hV : IsOpen V := by
    apply hU.preimage
    fun_prop
  have hEq : ∀ n, EqOn (iteratedDeriv n (fun h : ℂ => f (Y, h)))
      (fun h => formalHPartial S f n (Y, h)) V := by
    intro m
    induction m with
    | zero =>
        intro h hh
        simp [formalHPartial]
    | succ m ih =>
        intro h hh
        calc
          iteratedDeriv (m + 1) (fun u : ℂ => f (Y, u)) h =
              derivWithin (iteratedDeriv m (fun u : ℂ => f (Y, u))) V h := by
                rw [iteratedDeriv_succ, derivWithin_of_isOpen hV hh]
          _ = derivWithin (fun u : ℂ => formalHPartial S f m (Y, u)) V h :=
                derivWithin_congr ih (ih hh)
          _ = deriv (fun u : ℂ => formalHPartial S f m (Y, u)) h :=
                derivWithin_of_isOpen hV hh
          _ = formalHPartial S f (m + 1) (Y, h) := by
                have hanalytic : AnalyticAt ℂ (formalHPartial S f m) (Y, h) :=
                  formalHPartial_analytic S hf m (Y, h) hh
                have houter : HasFDerivAt (formalHPartial S f m)
                    (fderiv ℂ (formalHPartial S f m) (Y, h)) (Y, h) :=
                  hanalytic.differentiableAt.hasFDerivAt
                let L : ℂ →L[ℂ] FormalPoint S × ℂ :=
                  ContinuousLinearMap.inr ℂ (FormalPoint S) ℂ
                have hL : HasFDerivAt (fun u : ℂ => L u) L h := L.hasFDerivAt
                have hline : HasFDerivAt (fun u : ℂ => (Y, u)) L h := by
                  convert hL.const_add (Y, 0) using 1 <;> ext <;> simp [L]
                have hcomp := HasFDerivAt.comp h houter hline
                simpa [formalHPartial, L, ContinuousLinearMap.comp_apply, Function.comp_def] using
                  hcomp.hasDerivAt.deriv
  exact hEq n (by simpa [V] using hYt)

private def formalFieldRoom (S : AdditiveASpec) (ρ₀ η₀ : ℝ)
    (P : FormalPoint S → ℂ → ℂ) : Set (FormalPoint S × ℂ) :=
  {z | z.1 ∈ formalRoom S ρ₀ η₀ ∧
    formalFieldArgs S z.1 (P z.1 z.2) ∈ S.field.domain}

private lemma formalFieldRoom_isOpen (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (P : FormalPoint S → ℂ → ℂ)
    (hroom : IsOpen (formalRoom S ρ₀ η₀))
    (hP : AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => P z.1 z.2)
      (formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ))) :
    IsOpen (formalFieldRoom S ρ₀ η₀ P) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hbaseOpen : IsOpen (formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ)) :=
    hroom.prod isOpen_univ
  have hbase : z ∈ formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ) :=
    ⟨hz.1, mem_univ _⟩
  have hPz : AnalyticAt ℂ (fun w : FormalPoint S × ℂ => P w.1 w.2) z := hP z hbase
  have hargs : AnalyticAt ℂ
      (fun w : FormalPoint S × ℂ => formalFieldArgs S w.1 (P w.1 w.2)) z := by
    have hpair : AnalyticAt ℂ
        (fun w : FormalPoint S × ℂ => (w.1, P w.1 w.2)) z :=
      analyticAt_fst.prod hPz
    have hformal : AnalyticAt ℂ
        (fun w : FormalPoint S × ℂ => formalFieldArgs S w.1 w.2)
        (z.1, P z.1 z.2) := formalFieldArgs_joint_analytic S _ (mem_univ _)
    exact AnalyticAt.comp₂ hformal analyticAt_fst hPz
  have hbaseNhd := hbaseOpen.mem_nhds hbase
  have hdomainNhd := hargs.continuousAt.preimage_mem_nhds
    (S.field.domain_open.mem_nhds hz.2)
  apply Filter.mem_of_superset (Filter.inter_mem hbaseNhd hdomainNhd)
  intro w hw
  exact ⟨hw.1.1, hw.2⟩

private lemma formalFieldJoint_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (P : FormalPoint S → ℂ → ℂ)
    (hP : AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => P z.1 z.2)
      (formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ))) :
    AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => formalField S z.1 (P z.1 z.2))
      (formalFieldRoom S ρ₀ η₀ P) := by
  intro z hz
  have hbase : z ∈ formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ) :=
    ⟨hz.1, mem_univ _⟩
  have hPz : AnalyticAt ℂ (fun w : FormalPoint S × ℂ => P w.1 w.2) z := hP z hbase
  have hpair : AnalyticAt ℂ
      (fun w : FormalPoint S × ℂ => (w.1, P w.1 w.2)) z :=
    analyticAt_fst.prod hPz
  have hargs : AnalyticAt ℂ
      (fun w : FormalPoint S × ℂ => formalFieldArgs S w.1 (P w.1 w.2)) z :=
    AnalyticAt.comp₂ (formalFieldArgs_joint_analytic S _ (mem_univ _))
      analyticAt_fst hPz
  have hfieldAt : AnalyticAt ℂ S.field.value
      (formalFieldArgs S z.1 (P z.1 z.2)) := S.field.analytic _ hz.2
  have hfieldComp : AnalyticAt ℂ
      (S.field.value ∘ (fun w : FormalPoint S × ℂ =>
        formalFieldArgs S w.1 (P w.1 w.2))) z :=
    AnalyticAt.comp hfieldAt hargs
  simpa [formalField, Function.comp_def] using hfieldComp

private lemma formalFieldArgs_zero_mem_domain (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    formalFieldArgs S Y 0 ∈ S.field.domain := by
  let X : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let X' : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let η : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hXle : ‖X‖ ≤ ‖X'‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm X' (Fin.castAdd 1 i)
  have hX : ‖X‖ < S.profileRadius := hXle.trans_lt (hY.1.trans_le hρS)
  have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := hY.2.trans_le hηS
  change Fin.append (Fin.append X (fun _ : Fin 1 => (0 : ℂ))) η ∈ S.field.domain
  exact S.larger_room X 0 η hX (by simpa using S.stateRadius_positive) hη

private lemma formalForcing_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hroom : IsOpen (formalRoom S ρ₀ η₀)) (hρS : ρ₀ ≤ S.profileRadius)
    (hηS : η₀ ≤ S.parameterRadius) (P : FormalPoint S → ℂ → ℂ)
    (hP : AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => P z.1 z.2)
      (formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ)))
    (hPzero : ∀ Y ∈ formalRoom S ρ₀ η₀, P Y 0 = 0) (j : ℕ) :
    AnalyticOnNhd ℂ (formalForcing S P j) (formalRoom S ρ₀ η₀) := by
  let T := formalFieldRoom S ρ₀ η₀ P
  let G : FormalPoint S × ℂ → ℂ := fun z => formalField S z.1 (P z.1 z.2)
  have hTopen : IsOpen T := formalFieldRoom_isOpen S P hroom hP
  have hG : AnalyticOnNhd ℂ G T := formalFieldJoint_analytic S P hP
  have hpartial : AnalyticOnNhd ℂ (formalHPartial S G j) T :=
    formalHPartial_analytic S hG j
  have hline : AnalyticOnNhd ℂ (fun Y : FormalPoint S => (Y, (0 : ℂ)))
      (formalRoom S ρ₀ η₀) := by
    intro Y hY
    exact analyticAt_id.prod analyticAt_const
  have hpartialRoom : AnalyticOnNhd ℂ (fun Y => formalHPartial S G j (Y, (0 : ℂ)))
      (formalRoom S ρ₀ η₀) :=
    hpartial.comp hline (by
      intro Y hY
      have hargs0 : formalFieldArgs S Y (P Y 0) ∈ S.field.domain := by
        rw [hPzero Y hY]
        exact formalFieldArgs_zero_mem_domain S hρS hηS hY
      exact ⟨hY, by simpa using hargs0⟩)
  have hEq : EqOn (formalForcing S P j)
      (fun Y => formalHPartial S G j (Y, (0 : ℂ)) * (j.factorial : ℂ)⁻¹)
      (formalRoom S ρ₀ η₀) := by
    intro Y hY
    have hY0 : (Y, 0) ∈ T :=
      ⟨hY, by
        have hargs0 : formalFieldArgs S Y (P Y 0) ∈ S.field.domain := by
          rw [hPzero Y hY]
          exact formalFieldArgs_zero_mem_domain S hρS hηS hY
        simpa using hargs0⟩
    have heq := iteratedDeriv_eq_formalHPartial S hTopen hG Y 0 hY0 j
    change iteratedDeriv j (fun h => G (Y, h)) 0 / (j.factorial : ℂ) = _
    rw [heq]
    simp [div_eq_mul_inv]
  intro Y hY
  have hscaled : AnalyticAt ℂ
      (fun Z => formalHPartial S G j (Z, (0 : ℂ)) * (j.factorial : ℂ)⁻¹) Y :=
    (hpartialRoom Y hY).mul analyticAt_const
  have heventually : formalForcing S P j =ᶠ[𝓝 Y]
      (fun Z => formalHPartial S G j (Z, 0) * (j.factorial : ℂ)⁻¹) := by
    filter_upwards [hroom.mem_nhds hY] with Z hZ
    exact hEq hZ
  exact hscaled.congr heventually.symm

private lemma formalDiagonal_analytic (S : AdditiveASpec) :
    AnalyticOnNhd ℂ (formalDiagonal S) univ := by
  intro Y hY
  change AnalyticAt ℂ
    (fun Y : FormalPoint S => (S.sign : ℂ) *
      (1 + Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)))) Y
  have hcoord := formalCoordinate_analytic S
    (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) Y (mem_univ _)
  exact analyticAt_const.mul (analyticAt_const.add hcoord)

private lemma formalDiagonal_ne_zero (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) (hρ1 : ρ₀ ≤ 1 / 2) :
    formalDiagonal S Y ≠ 0 := by
  have hZ : ‖Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ < 1 := by
    calc
      ‖Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤
          ‖fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)‖ :=
        norm_le_pi_norm
          (fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i))
          (Fin.last S.slow.count)
      _ < ρ₀ := hY.1
      _ ≤ 1 / 2 := hρ1
      _ < 1 := by norm_num
  have hsum : (1 : ℂ) + Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) ≠ 0 := by
    intro hz
    have hz' : Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) + 1 = 0 := by
      simpa [add_comm] using hz
    have hminus : Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = -1 :=
      eq_neg_of_add_eq_zero_left hz'
    have : ‖Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ = 1 := by
      rw [hminus]
      simp
    exact (ne_of_lt hZ) this
  have hsign : (S.sign : ℂ) ≠ 0 := by
    rcases S.sign_choice with h | h <;> simp [h]
  exact mul_ne_zero hsign hsum

private lemma formalDiagonalInv_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hroom : ∀ Y ∈ formalRoom S ρ₀ η₀, formalDiagonal S Y ≠ 0) :
    AnalyticOnNhd ℂ (fun Y => (formalDiagonal S Y)⁻¹) (formalRoom S ρ₀ η₀) := by
  intro Y hY
  exact (analyticAt_inv (hroom Y hY)).comp
    ((formalDiagonal_analytic S) Y (mem_univ _))

/- Proof sketch. `formalRoom` is open (strict inequalities of continuous functions). Induction
on `j` proving simultaneously that `(formalGraphState S j).2` is analytic on the room and that
`(Y, h) ↦ (formalGraphState S j).1 Y h` is analytic on `room × univ` with value `0` at `h = 0`
(a polynomial in `h` with analytic coefficients). Step: `formalEuler` of an analytic function is
analytic (`AnalyticOnNhd.fderiv`, evaluation at a constant vector, multiplication by coordinate
functions); `formalDiagonal` is analytic and nonzero (`‖Z‖ < ρ₀ ≤ 1/2`); for `formalForcing`,
`(Y, h) ↦ formalField S Y (P Y h)` is analytic near `room × {0}` since `formalFieldArgs` lands
in `S.field.domain` by `S.larger_room` when `‖P Y h‖ < S.stateRadius` (true near `h = 0`), and the
`j`-th `h`-derivative at `0` of a jointly analytic function is analytic in `Y`
(`iteratedDeriv` via iterated `fderiv`, `AnalyticOnNhd.iteratedFDeriv`, then composition with
`Y ↦ (Y, 0)`). -/
/-- The formal graph coefficients are analytic on the formal room. -/
theorem formal_graph_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    IsOpen (formalRoom S ρ₀ η₀) ∧ ∀ j, AnalyticOnNhd ℂ (formalGraph S j) (formalRoom S ρ₀ η₀) := by
  have hroom : IsOpen (formalRoom S ρ₀ η₀) := formalRoom_isOpen S ρ₀ η₀
  have hstate : ∀ j,
      AnalyticOnNhd ℂ (formalGraph S j) (formalRoom S ρ₀ η₀) ∧
      AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ =>
        (formalGraphState S j).1 z.1 z.2)
        (formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ)) ∧
      ∀ Y ∈ formalRoom S ρ₀ η₀, (formalGraphState S j).1 Y 0 = 0 := by
    intro j
    induction j with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · simpa [formalGraph, formalGraphState] using
            (analyticOnNhd_const (𝕜 := ℂ) (s := formalRoom S ρ₀ η₀) (v := (0 : ℂ)))
        · simpa [formalGraphState] using
            (analyticOnNhd_const (𝕜 := ℂ)
              (s := formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ)) (v := (0 : ℂ)))
        · intro Y hY
          rfl
    | succ j ih =>
        rcases ih with ⟨hcoef, hpoly, hzero⟩
        have hforcing : AnalyticOnNhd ℂ
            (formalForcing S (formalGraphState S j).1 j) (formalRoom S ρ₀ η₀) :=
          formalForcing_analytic S hroom hρS hηS (formalGraphState S j).1 hpoly hzero j
        have heuler : AnalyticOnNhd ℂ (formalEuler S (formalGraph S j))
            (formalRoom S ρ₀ η₀) := formalEuler_analytic S _ hcoef
        have hdiag : ∀ Y ∈ formalRoom S ρ₀ η₀, formalDiagonal S Y ≠ 0 := by
          intro Y hY
          exact formalDiagonal_ne_zero S hY hρ1
        have hinv : AnalyticOnNhd ℂ (fun Y => (formalDiagonal S Y)⁻¹)
            (formalRoom S ρ₀ η₀) := formalDiagonalInv_analytic S hdiag
        have hnewcoef : AnalyticOnNhd ℂ (formalGraph S (j + 1))
            (formalRoom S ρ₀ η₀) := by
          intro Y hY
          have hEulerY := heuler Y hY
          have hForcingY := hforcing Y hY
          have hInvY := hinv Y hY
          have hcoefY := hcoef Y hY
          have hmult : AnalyticAt ℂ
              (fun Z => (j : ℂ) * formalGraph S j Z) Y :=
            analyticAt_const.mul hcoefY
          have hinside : AnalyticAt ℂ
              (fun Z => formalEuler S (formalGraph S j) Z -
                (j : ℂ) * formalGraph S j Z -
                formalForcing S (formalGraphState S j).1 j Z) Y :=
            (hEulerY.sub hmult).sub hForcingY
          change AnalyticAt ℂ (fun Z => (formalDiagonal S Z)⁻¹ *
            (formalEuler S (formalGraph S j) Z -
              (j : ℂ) * formalGraph S j Z -
              formalForcing S (formalGraphState S j).1 j Z)) Y
          exact hInvY.mul hinside
        have hnewpoly : AnalyticOnNhd ℂ
            (fun z : FormalPoint S × ℂ => (formalGraphState S (j + 1)).1 z.1 z.2)
            (formalRoom S ρ₀ η₀ ×ˢ (univ : Set ℂ)) := by
          intro z hz
          have hpolyZ := hpoly z hz
          have hcoefZ := hnewcoef z.1 hz.1
          have hcoefJoint : AnalyticAt ℂ
              (fun w : FormalPoint S × ℂ => formalGraph S (j + 1) w.1) z :=
            hcoefZ.comp analyticAt_fst
          have hpow : AnalyticAt ℂ (fun w : FormalPoint S × ℂ => w.2 ^ (j + 1)) z :=
            analyticAt_snd.pow (j + 1)
          change AnalyticAt ℂ (fun w : FormalPoint S × ℂ =>
            (formalGraphState S j).1 w.1 w.2 +
              formalGraph S (j + 1) w.1 * w.2 ^ (j + 1)) z
          exact hpolyZ.add (hcoefJoint.mul hpow)
        have hnewzero : ∀ Y ∈ formalRoom S ρ₀ η₀,
            (formalGraphState S (j + 1)).1 Y 0 = 0 := by
          intro Y hY
          simp [formalGraphState, formalGraphStep, hzero Y hY]
        exact ⟨hnewcoef, hnewpoly, hnewzero⟩
  exact ⟨hroom, fun j => (hstate j).1⟩

end Hilbert16.AdditiveA
