import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.ExponentialRemainderData
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The scalar Taylor defect has the finite formula at every derivative word. -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Set Filter
open scoped BigOperators Topology

variable {d : ℕ}

private theorem expJetSplit_length (slot : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) :
    ∀ vs ∈ expJetSplit slot us, vs.length = us.length := by
  induction us with
  | nil => simp [expJetSplit]
  | cons u us ih =>
      intro vs hvs
      simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
      rcases hvs with hvs | ⟨ws, hws, rfl⟩
      · subst vs
        simp
      · simp [ih ws hws]

private theorem fderiv_jetProduct_split (slot : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) (f : ComplexSpace d → ℂ)
    (x : ComplexSpace d)
    (hh : ∀ u, DifferentiableAt ℝ (complexIndependentJet u f) x) :
    fderiv ℝ (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
      ((expJetSplit slot us).map fun vs =>
        ((vs.map fun u => complexIndependentJet u f x).prod)).sum := by
  induction us with
  | nil => simp [expJetSplit]
  | cons u us ih =>
      have hhead : DifferentiableAt ℝ (complexIndependentJet u f) x := hh u
      have htail : DifferentiableAt ℝ
          (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x :=
        differentiableAt_list_prod_single us f x (fun v _ => hh v)
      have hfun : (fun y => (((u :: us).map fun u => complexIndependentJet u f y).prod)) =
          (fun y => complexIndependentJet u f y *
            ((us.map fun u => complexIndependentJet u f y).prod)) := by
        funext y
        simp only [List.map_cons, List.prod_cons]
      rw [hfun, fderiv_mul_pair (fun y => complexIndependentJet u f y)
        (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) hhead htail]
      have hhead' : fderiv ℝ (complexIndependentJet u f) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) =
          complexIndependentJet (slot :: u) f x := rfl
      rw [hhead', ih]
      simp only [expJetSplit, List.map_cons, List.map_map,
        List.prod_cons, List.sum_cons,
        list_sum_map_mul_left, Function.comp_def]

private theorem jetProduct_expRemainder_slot_local {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (slot : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) (N : ℕ)
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot] (fun y =>
      ((us.map fun u => complexIndependentJet u f y).prod) *
        (Complex.exp (f y) - exponentialTaylor N (f y))) x =
      (((expJetSplit slot us).map fun vs =>
        (vs.map fun u => complexIndependentJet u f x).prod).sum) *
          (Complex.exp (f x) - exponentialTaylor N (f x)) +
      ((us.map fun u => complexIndependentJet u f x).prod) *
        complexIndependentJet [slot] f x *
          (Complex.exp (f x) - exponentialTaylor (N - 1) (f x)) := by
  rcases slot with ⟨j, imaginary⟩
  have hh : ∀ u, DifferentiableAt ℝ (complexIndependentJet u f) x := by
    intro u
    exact ((independentJet_smooth hU hf u).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have hprod : DifferentiableAt ℝ
      (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x :=
    differentiableAt_list_prod_single us f x (fun u _ => hh u)
  have hrem : DifferentiableAt ℝ
      (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x :=
    ((hf.cexp.sub (exponentialTaylor_smooth hf N)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have hprod' := fderiv_jetProduct_split (j, imaginary) us f x hh
  have hrem' : fderiv ℝ (fun y => Complex.exp (f y) -
        exponentialTaylor N (f y)) x
        (Pi.single j (if imaginary then Complex.I else 1)) =
      (Complex.exp (f x) - exponentialTaylor (N - 1) (f x)) *
        complexIndependentJet [(j, imaginary)] f x := by
    simpa only [complexIndependentJet] using
      (independentJet_exp_sub_taylor_slot hU hf (j, imaginary) hx N)
  change fderiv ℝ (fun y =>
      ((us.map fun u => complexIndependentJet u f y).prod) *
        (Complex.exp (f y) - exponentialTaylor N (f y))) x
      (Pi.single j (if imaginary then Complex.I else 1)) = _
  rw [fderiv_fun_mul hprod hrem, add_apply]
  show ((us.map fun u => complexIndependentJet u f x).prod) •
        fderiv ℝ (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x
          (Pi.single j (if imaginary then Complex.I else 1)) +
      (Complex.exp (f x) - exponentialTaylor N (f x)) •
        fderiv ℝ (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x
          (Pi.single j (if imaginary then Complex.I else 1)) = _
  rw [hprod', hrem', smul_eq_mul]
  ring

private theorem exponentialRemainderJetEval_slot_local {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (slot : ComplexDerivativeSlot d)
    (word : List (ComplexDerivativeSlot d)) (N : ℕ)
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot]
      (fun y => exponentialRemainderJetEval (expJetForm word) N f y) x =
      exponentialRemainderJetEval (expJetForm (slot :: word)) N f x := by
  rcases slot with ⟨j, imaginary⟩
  have hjet : ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u f) y := by
    intro u y hy
    exact ((independentJet_smooth hU hf u).contDiffAt
      (hU.mem_nhds hy)).differentiableAt (by simp)
  have hdefect_smooth (M : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => Complex.exp (f y) - exponentialTaylor M (f y)) U :=
    hf.cexp.sub (exponentialTaylor_smooth hf M)
  have hterm_diff : ∀ p ∈ expJetForm word,
      DifferentiableAt ℝ (fun y => exponentialRemainderJetTerm N f p y) x := by
    intro p hp
    obtain ⟨c, us⟩ := p
    change DifferentiableAt ℝ (fun y =>
      (c * ((us.map fun u => complexIndependentJet u f y).prod)) *
        (Complex.exp (f y) - exponentialTaylor (N - us.length) (f y))) x
    have hprod : DifferentiableAt ℝ
        (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x :=
      differentiableAt_list_prod_single us f x (fun u _ => hjet u x hx)
    have hscaled : DifferentiableAt ℝ
        (fun y => c * ((us.map fun u => complexIndependentJet u f y).prod)) x := by
      exact DifferentiableAt.const_mul hprod c
    have hrem : DifferentiableAt ℝ
        (fun y => Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)) x :=
      ((hdefect_smooth (N - us.length)).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
    exact hscaled.mul hrem
  have hterm : ∀ c (us : List (List (ComplexDerivativeSlot d))),
      fderiv ℝ (fun y => exponentialRemainderJetTerm N f (c, us) y) x
          (Pi.single j (if imaginary then Complex.I else 1)) =
        ((expJetSplit (j, imaginary) us).map fun vs =>
          exponentialRemainderJetTerm N f (c, vs) x).sum +
        exponentialRemainderJetTerm N f (c, us ++ [[(j, imaginary)]]) x := by
    intro c us
    have hprod : DifferentiableAt ℝ
        (fun y => ((us.map fun u => complexIndependentJet u f y).prod)) x :=
      differentiableAt_list_prod_single us f x (fun u _ => hjet u x hx)
    let prodFun : ComplexSpace d → ℂ :=
      fun y => ((us.map fun u => complexIndependentJet u f y).prod)
    let remFun : ComplexSpace d → ℂ :=
      fun y => Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)
    have hrem : DifferentiableAt ℝ
        remFun x :=
      ((hdefect_smooth (N - us.length)).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
    have hlocal := jetProduct_expRemainder_slot_local hU hf
      (j, imaginary) us (N - us.length) hx
    have hlocal' : fderiv ℝ (prodFun * remFun) x
        (Pi.single j (if imaginary then Complex.I else 1)) =
      (((expJetSplit (j, imaginary) us).map fun vs =>
        (vs.map fun u => complexIndependentJet u f x).prod).sum) *
          (Complex.exp (f x) - exponentialTaylor (N - us.length) (f x)) +
      ((us.map fun u => complexIndependentJet u f x).prod) *
        complexIndependentJet [(j, imaginary)] f x *
          (Complex.exp (f x) - exponentialTaylor ((N - us.length) - 1) (f x)) := by
      change fderiv ℝ (fun y => prodFun y * remFun y) x
        (Pi.single j (if imaginary then Complex.I else 1)) = _
      simpa only [complexIndependentJet, prodFun, remFun] using hlocal
    have hterm_fun : (fun y => exponentialRemainderJetTerm N f (c, us) y) =
        (fun y => c * (prodFun * remFun) y) := by
      funext y
      change (c * ((us.map fun u => complexIndependentJet u f y).prod)) *
          (Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)) =
        c * (((us.map fun u => complexIndependentJet u f y).prod) *
          (Complex.exp (f y) - exponentialTaylor (N - us.length) (f y)) )
      ring
    have hsplit_terms :
        ((expJetSplit (j, imaginary) us).map fun vs =>
          exponentialRemainderJetTerm N f (c, vs) x).sum =
        c * (((expJetSplit (j, imaginary) us).map fun vs =>
          (vs.map fun u => complexIndependentJet u f x).prod).sum *
            (Complex.exp (f x) - exponentialTaylor (N - us.length) (f x))) := by
      have hpoint : ∀ vs ∈ expJetSplit (j, imaginary) us,
          exponentialRemainderJetTerm N f (c, vs) x =
            c * (((vs.map fun u => complexIndependentJet u f x).prod) *
              (Complex.exp (f x) - exponentialTaylor (N - us.length) (f x))) := by
        intro vs hvs
        simp only [exponentialRemainderJetTerm,
          expJetSplit_length (j, imaginary) us vs hvs]
        ring
      calc
        _ = ((expJetSplit (j, imaginary) us).map fun vs =>
            c * (((vs.map fun u => complexIndependentJet u f x).prod) *
              (Complex.exp (f x) - exponentialTaylor (N - us.length) (f x)))).sum := by
              apply list_sum_congr
              intro vs hvs
              exact hpoint vs hvs
        _ = c * (((expJetSplit (j, imaginary) us).map fun vs =>
              (vs.map fun u => complexIndependentJet u f x).prod).sum *
                (Complex.exp (f x) - exponentialTaylor (N - us.length) (f x))) := by
              rw [list_sum_map_mul_left, ← list_sum_map_mul_right]
    have happended :
        exponentialRemainderJetTerm N f (c, us ++ [[(j, imaginary)]]) x =
          c * ((((us.map fun u => complexIndependentJet u f x).prod) *
            complexIndependentJet [(j, imaginary)] f x) *
              (Complex.exp (f x) - exponentialTaylor (N - (us.length + 1)) (f x))) := by
      simp only [exponentialRemainderJetTerm, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.length_append, List.length_cons, List.length_nil, mul_one]
      ring
    have hN : N - us.length - 1 = N - (us.length + 1) := by omega
    change fderiv ℝ (fun y => exponentialRemainderJetTerm N f (c, us) y) x
        (Pi.single j (if imaginary then Complex.I else 1)) = _
    rw [hterm_fun, fderiv_const_mul (hprod.mul hrem) c,
      smul_apply, smul_eq_mul, hlocal']
    rw [hN, mul_add, ← hsplit_terms, ← happended]
  have hsum := fderiv_list_sum_indexed (expJetForm word)
    (fun p y => exponentialRemainderJetTerm N f p y) x
    (Pi.single j (if imaginary then Complex.I else 1)) hterm_diff
  have hrec : exponentialRemainderJetEval (expJetForm ( (j, imaginary) :: word)) N f x =
      ((expJetForm word).map fun (c, us) =>
        ((expJetSplit (j, imaginary) us).map fun vs =>
          exponentialRemainderJetTerm N f (c, vs) x).sum +
        exponentialRemainderJetTerm N f (c, us ++ [[(j, imaginary)]]) x).sum := by
    rw [show expJetForm ((j, imaginary) :: word) =
      (expJetForm word).flatMap (fun (c, us) =>
        ((expJetSplit (j, imaginary) us).map fun vs => (c, vs)) ++
          [(c, us ++ [[(j, imaginary)]])]) from rfl]
    unfold exponentialRemainderJetEval
    rw [List.map_flatMap, list_sum_flatMap]
    apply list_sum_congr
    intro p hp
    obtain ⟨c, us⟩ := p
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change fderiv ℝ (fun y =>
      ((expJetForm word).map fun p => exponentialRemainderJetTerm N f p y).sum) x
      (Pi.single j (if imaginary then Complex.I else 1)) =
    exponentialRemainderJetEval (expJetForm ((j, imaginary) :: word)) N f x
  rw [hsum, hrec]
  apply list_sum_congr
  intro p hp
  obtain ⟨c, us⟩ := p
  exact hterm c us

/-- The scalar Taylor defect has the finite formula at every derivative word.
Induct on word; the empty case unfolds expJetForm. In the cons case the
induction identity holds on the open room, hence near x; transport one
fderiv through this local equality and invoke exponentialRemainderJetEval_slot.
Source: 04-calculus.tex:299–313,325–346. -/
theorem independentJet_exp_sub_taylor_word {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot d)) (N : ℕ)
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word
      (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x =
      exponentialRemainderJetEval (expJetForm word) N f x := by
  induction word generalizing x with
  | nil =>
      simp [complexIndependentJet, expJetForm, exponentialRemainderJetEval,
        exponentialRemainderJetTerm]
  | cons slot word ih =>
      let defect : ComplexSpace d → ℂ :=
        fun y => Complex.exp (f y) - exponentialTaylor N (f y)
      have hdefect : ContDiffOn ℝ (⊤ : ℕ∞) defect U := by
        dsimp [defect]
        exact hf.cexp.sub (exponentialTaylor_smooth hf N)
      have hlocal : complexIndependentJet word defect =ᶠ[𝓝 x]
          (fun y => exponentialRemainderJetEval (expJetForm word) N f y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      change fderiv ℝ (complexIndependentJet word defect) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq]
      exact exponentialRemainderJetEval_slot_local hU hf slot word N hx

end Hilbert16.ExponentialMonomial
