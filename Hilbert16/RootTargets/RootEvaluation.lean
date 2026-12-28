import Mathlib.Analysis.Calculus.FDeriv.Congr
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.RootTargets.RootFormula
/-
The first-band coupled formula evaluates as the raw root jet.

No selected exponent precedes the first band, so the normalization factor is
identically one. Every jet of the formula on the room is the corresponding
jet of the raw root atom.
Source: 03-separation.tex:114–120,270–294.
-/
namespace Hilbert16.RootTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Atoms of a finite sum are the atoms of its summands. -/
theorem atoms_sum (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = (fs.map PacketFormula.atoms).flatten := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    rw [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
    have hfold : (List.foldr PacketFormula.add (.constant 0) fs).atoms =
        (PacketFormula.sum fs).atoms := by simp [PacketFormula.sum]
    rw [hfold, ih]
    simp

/-- A normalization atom is one current-band logarithm. -/
theorem normalization_atoms (sign : Bool) (j : Fin m) (ν : Space m) :
    (PacketFormula.normalization sign j ν).atoms =
      (List.ofFn fun i : Fin m => [PacketAtom.logarithm (C := C) sign j i]).flatten := by
  rw [PacketFormula.normalization, PacketFormula.atoms, atoms_sum, List.map_ofFn]
  refine congrArg List.flatten ?_
  refine congrArg List.ofFn ?_
  funext i
  simp [PacketFormula.atoms]

/-- The coupled formula uses the raw atom and one logarithm at each node. -/
theorem coupledFormula_atoms (sign : Bool) (j p : Fin m) (ell : Space m) :
    (coupledFormula sign j p ell).atoms =
      PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ ::
        (List.ofFn fun i : Fin m => [PacketAtom.logarithm (C := C) sign j i]).flatten := by
  simp [coupledFormula, PacketFormula.atoms, normalization_atoms]

/-- Every atom of a coupled formula is its raw packet or a current logarithm. -/
theorem mem_coupledFormula_atoms (sign : Bool) (j p : Fin m) (ell : Space m)
    {a : PacketAtom C} (ha : a ∈ (coupledFormula sign j p ell).atoms) :
    a = .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ ∨
      ∃ i : Fin m, a = .logarithm sign j i := by
  rw [coupledFormula_atoms] at ha
  simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn] at ha
  rcases ha with rfl | ⟨l, ⟨i, hl⟩, ha⟩
  · exact Or.inl rfl
  · subst hl
    simp only [List.mem_singleton] at ha
    exact Or.inr ⟨i, ha⟩

/-- A constant multiple of an exponential atom is regular at every point. -/
theorem mul_constant_exp_atom_regular (c : ℂ) (a : PacketAtom C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.mul (.constant c) (.exp (.atom a))).RegularAt v x := by
  simp [PacketFormula.RegularAt]

/-- A sum of pointwise regular formulas is regular. -/
theorem regular_sum (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (h : ∀ f ∈ fs, f.RegularAt v x) : (PacketFormula.sum fs).RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    have hterm : (PacketFormula.sum (f :: fs)).RegularAt v x =
        (f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x) := by
      simp [PacketFormula.sum, List.foldr_cons, PacketFormula.RegularAt]
    rw [hterm]
    exact ⟨h f (by simp), ih fun g hg => h g (by simp [hg])⟩

/-- Normalization is regular for every ambient assignment. -/
theorem normalization_regular (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).RegularAt v x := by
  have hterm : (PacketFormula.normalization sign j ν).RegularAt v x =
      (PacketFormula.sum (List.ofFn fun i : Fin m =>
        PacketFormula.mul (.constant (ν i : ℂ))
          (.exp (.atom (.logarithm sign j i))))).RegularAt v x := by
    simp [PacketFormula.normalization, PacketFormula.RegularAt]
  rw [hterm]
  refine regular_sum _ _ _ ?_
  intro f hf
  rw [List.mem_ofFn] at hf
  rcases hf with ⟨i, rfl⟩
  exact mul_constant_exp_atom_regular _ _ _ _

/-- The first-band coupled formula is regular for every ambient assignment. -/
theorem coupledFormula_regular (sign : Bool) (j p : Fin m) (ell : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (coupledFormula sign j p ell).RegularAt v x := by
  have hterm : (coupledFormula sign j p ell).RegularAt v x =
      ((PacketFormula.atom (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩)).RegularAt v x ∧
        (PacketFormula.normalization sign j
          (fun i => if j ≤ i ∧ i < p then ell i else 0)).RegularAt v x) := by
    simp [coupledFormula, PacketFormula.RegularAt]
  rw [hterm]
  exact ⟨by simp [PacketFormula.RegularAt], normalization_regular _ _ _ _ _⟩

/-- Independent jets agree at a point when the functions agree on a neighborhood. -/
theorem complexIndependentJet_eqOn {d : ℕ} (word : List (ComplexDerivativeSlot d))
    {f g : ComplexSpace d → ℂ} {W : Set (ComplexSpace d)} (hW : IsOpen W)
    (hfg : EqOn f g W) {x : ComplexSpace d} (hx : x ∈ W) :
    complexIndependentJet word f x = complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => exact hfg hx
  | cons slot rest ih =>
    rcases slot with ⟨j, imaginary⟩
    change fderiv ℝ (complexIndependentJet rest f) x _ =
      fderiv ℝ (complexIndependentJet rest g) x _
    have hfun : EqOn (complexIndependentJet rest f) (complexIndependentJet rest g) W :=
      fun y hy => ih hy
    have heq : complexIndependentJet rest f =ᶠ[𝓝 x] complexIndependentJet rest g :=
      eventuallyEq_of_mem (hW.mem_nhds hx) hfun
    rw [heq.fderiv_eq]

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The first-band local formula at one point of the room where the evaluation represents the
raw root. Source: 03-separation.tex:270–294; 04-calculus.tex:101–109. -/
theorem root_coupled_local_formula_at (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) (ell : Space m)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign p).domain)
    (hzD : z ∈ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (coupledFormula sign p p ell).atoms, ∃ r : a.function.Representative,
        a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
          EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, (coupledFormula sign p p ell).RegularAt v x) ∧
      ∀ word, (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet word z =
        complexIndependentJet word ((coupledFormula sign p p ell).eval v) (T.input z) := by
  let label : PacketLabel m := ⟨p.castSucc, prefixCoefficients ell p⟩
  obtain ⟨Wp, rraw, hWp, hzWp, htag, hjet⟩ :=
    (E.raw sign label).locally_represented z hzD
  have hzraw : T.input z ∈ (C.raw sign label).domain rraw :=
    (hjet z ⟨hzWp, hzD⟩).1
  have hlog : ∀ i : Fin m, ∃ r : (C.logarithm sign p i).Representative,
      (C.logarithm sign p i).tag r = (E.logarithm sign p i).lift ∧
        T.input z ∈ (C.logarithm sign p i).domain r := by
    intro i
    obtain ⟨Wl, rl, -, hzl, htagl, hjetl⟩ :=
      (E.logarithm sign p i).locally_represented z hz
    exact ⟨rl, htagl, (hjetl z ⟨hzl, hz⟩).1⟩
  choose rlog htagl hzinl using hlog
  let W : Set (ComplexSpace (n + k)) :=
    (C.raw sign label).domain rraw ∩
      ⋂ i : Fin m, (C.logarithm sign p i).domain (rlog i)
  have hW : IsOpen W :=
    (C.raw sign label).domain_open rraw |>.inter
      (isOpen_iInter_of_finite fun i => (C.logarithm sign p i).domain_open (rlog i))
  have hzW : T.input z ∈ W := by
    refine ⟨hzraw, ?_⟩
    rw [mem_iInter]
    exact hzinl
  let v : PacketAtom C → ComplexSpace (n + k) → ℂ
    | .raw _ _ => (C.raw sign label).value rraw
    | .logarithm s band i =>
        if s = sign ∧ band = p then (C.logarithm sign p i).value (rlog i) else fun _ => 0
    | _ => fun _ => 0
  refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_coupledFormula_atoms sign p p ell ha with rfl | ⟨i, rfl⟩
    · refine ⟨rraw, htag, inter_subset_left, ?_⟩
      intro x _hx
      rfl
    · refine ⟨rlog i, htagl i, ?_, ?_⟩
      · intro x hx
        exact (mem_iInter.mp hx.2) i
      · intro x _hx
        simp [v, PacketAtom.function, if_pos (And.intro rfl rfl)]
  · intro x _hx
    exact coupledFormula_regular sign p p ell v x
  · intro word
    have hrawjet : (E.raw sign label).jet word z =
        complexIndependentJet word ((C.raw sign label).value rraw) (T.input z) :=
      (hjet z ⟨hzWp, hzD⟩).2 word
    rw [hrawjet]
    have hagree : EqOn ((C.raw sign label).value rraw)
        ((coupledFormula sign p p ell).eval v) W := by
      intro x _hx
      rw [root_coupledFormula_eval sign hp ell v x]
    exact complexIndependentJet_eqOn word hW hagree hzW

/-- On the first-band room the coupled formula is locally the raw root jet. -/
theorem root_coupled_local_formula (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) (ell : Space m)
    (hraw : (T.geometry.room sign p).domain ⊆
      E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign p).domain) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ (coupledFormula sign p p ell).atoms, ∃ r : a.function.Representative,
        a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
          EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, (coupledFormula sign p p ell).RegularAt v x) ∧
      ∀ word, (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet word z =
        complexIndependentJet word ((coupledFormula sign p p ell).eval v) (T.input z) :=
  root_coupled_local_formula_at E sign hp ell hz (hraw hz)

/-- The first-band coupled formula, evaluated on the room by the raw root jet. -/
noncomputable def rootCoupledFormulaEvaluation (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) (ell : Space m)
    (hraw : (T.geometry.room sign p).domain ⊆
      E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩) :
    FormulaEvaluation E (coupledFormula sign p p ell) (T.geometry.room sign p).domain where
  atom_domains := by
    intro a ha
    rcases mem_coupledFormula_atoms sign p p ell ha with rfl | ⟨_, rfl⟩
    · exact hraw
    · exact subset_rfl
  jet := (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet
  local_formula := fun z hz => root_coupled_local_formula E sign hp ell hraw hz

/-- The constructed jets are the raw root jets. -/
theorem rootCoupledFormulaEvaluation_jet (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) (ell : Space m)
    (hraw : (T.geometry.room sign p).domain ⊆
      E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (rootCoupledFormulaEvaluation E sign hp ell hraw).jet word z =
      (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet word z := rfl

/-- The first-band coupled formula on the part of the room where the evaluation represents the
raw root; this is the domain of the root piece. Source: 03-separation.tex:91–112,270–294. -/
noncomputable def rootCoupledFormulaEvaluationOn (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) (ell : Space m) :
    FormulaEvaluation E (coupledFormula sign p p ell)
      ((T.geometry.room sign p).domain ∩ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩) where
  atom_domains := by
    intro a ha
    rcases mem_coupledFormula_atoms sign p p ell ha with rfl | ⟨_, rfl⟩
    · exact fun _ hz => hz.2
    · exact fun _ hz => hz.1
  jet := (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet
  local_formula := fun _ hz => root_coupled_local_formula_at E sign hp ell hz.1 hz.2

/-- The jets of the restricted root formula evaluation are the raw root jets. -/
theorem rootCoupledFormulaEvaluationOn_jet (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) (ell : Space m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (rootCoupledFormulaEvaluationOn E sign hp ell).jet word z =
      (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet word z := rfl

#print axioms atoms_sum
#print axioms root_coupled_local_formula_at
#print axioms rootCoupledFormulaEvaluationOn_jet
#print axioms normalization_atoms
#print axioms coupledFormula_atoms
#print axioms mem_coupledFormula_atoms
#print axioms coupledFormula_regular
#print axioms complexIndependentJet_eqOn
#print axioms root_coupled_local_formula
#print axioms rootCoupledFormulaEvaluation_jet

end Hilbert16.RootTargets
