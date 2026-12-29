import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.ExponentialMonomial.MonomialEstimates
/-!
# Polynomial packet assembly

The ordinary-terminal polynomial core and its finite request plan are assembled
with availability and the three differentiated analytic response obligations.
Source: 04-calculus.tex:95–109,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.Retest Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Nonnegativity of the current determination scale on every band room for
any packet test. -/
theorem packetTestScale_nonneg {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    0 ≤ ((T.geometry.determination sign j).scale j z).re := by
  have href := T.geometry.reference_positive sign j j z.re hz.1
  have hpositive : 0 < T.path.scale j z.re /
      (1 + T.path.referenceLog j z.re) ^ T.geometry.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact le_of_lt (hpositive.trans_le
    (T.geometry.retained_buffer sign j j z le_rfl hz))

/-- Map a packet atom of `polyOrdinaryTerminalCore A p` to the corresponding atom of `C`. -/
def polyToBaseAtom (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketAtom (polyOrdinaryTerminalCore A p) → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

/-- Predicate for packet atoms that do not reference `.raw`. -/
def PolyIsNonRawAtom {C' : PacketCore Tag F n b} : PacketAtom C' → Prop
  | .raw _ _ => False
  | .backgroundRaw _ _ _ => True
  | .background _ _ _ => True
  | .logarithm _ _ _ => True
  | .cutoff _ => True

/-- Map a packet formula of `polyOrdinaryTerminalCore A p` to the corresponding formula of `C`. -/
def polyToBaseFormula (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketFormula (polyOrdinaryTerminalCore A p) → PacketFormula C
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (polyToBaseAtom A p a)
  | .add f g => .add (polyToBaseFormula A p f) (polyToBaseFormula A p g)
  | .mul f g => .mul (polyToBaseFormula A p f) (polyToBaseFormula A p g)
  | .inv f => .inv (polyToBaseFormula A p f)
  | .exp f => .exp (polyToBaseFormula A p f)
  | .differentiate slot f => .differentiate slot (polyToBaseFormula A p f)

/-- Predicate for packet formulas whose atoms are all non-raw. -/
def PolyIsNonRawFormula {C' : PacketCore Tag F n b} : PacketFormula C' → Prop
  | .constant _ => True
  | .coordinate _ => True
  | .atom a => PolyIsNonRawAtom a
  | .add f g => PolyIsNonRawFormula f ∧ PolyIsNonRawFormula g
  | .mul f g => PolyIsNonRawFormula f ∧ PolyIsNonRawFormula g
  | .inv f => PolyIsNonRawFormula f
  | .exp f => PolyIsNonRawFormula f
  | .differentiate _ f => PolyIsNonRawFormula f

private theorem polyIsNonRawAtom_of_mem_atoms {C' : PacketCore Tag F n b}
    {f : PacketFormula C'} (hf : PolyIsNonRawFormula f) :
    ∀ a ∈ f.atoms, PolyIsNonRawAtom a := by
  induction f with
  | constant _ => intro _ h; cases h
  | coordinate _ => intro _ h; cases h
  | atom a =>
    intro b hb
    rcases List.mem_singleton.mp hb with rfl
    exact hf
  | add f g ihf ihg =>
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ihf hf.1 a ha
    · exact ihg hf.2 a ha
  | mul f g ihf ihg =>
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ihf hf.1 a ha
    · exact ihg hf.2 a ha
  | inv f ih => exact ih hf
  | exp f ih => exact ih hf
  | differentiate _ f ih => exact ih hf

private theorem polyToBaseAtom_mem_atoms (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula (polyOrdinaryTerminalCore A p))
    {a : PacketAtom (polyOrdinaryTerminalCore A p)} (ha : a ∈ f.atoms) :
    polyToBaseAtom A p a ∈ (polyToBaseFormula A p f).atoms := by
  induction f with
  | constant _ => cases ha
  | coordinate _ => cases ha
  | atom b =>
    rcases List.mem_singleton.mp ha with rfl
    exact List.mem_singleton.mpr rfl
  | add f g ihf ihg =>
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (ihf ha)
    · exact List.mem_append_right _ (ihg ha)
  | mul f g ihf ihg =>
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (ihf ha)
    · exact List.mem_append_right _ (ihg ha)
  | inv _ ih => exact ih ha
  | exp _ ih => exact ih ha
  | differentiate _ _ ih => exact ih ha

private theorem polyToBaseFormula_eval (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula (polyOrdinaryTerminalCore A p))
    (v_base : PacketAtom C → ComplexSpace (n + k) → ℂ) :
    f.eval (fun a => v_base (polyToBaseAtom A p a)) =
      (polyToBaseFormula A p f).eval v_base := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg =>
    funext x
    exact congrArg₂ (· + ·) (congrFun ihf x) (congrFun ihg x)
  | mul f g ihf ihg =>
    funext x
    exact congrArg₂ (· * ·) (congrFun ihf x) (congrFun ihg x)
  | inv f ih =>
    funext x
    exact congrArg Inv.inv (congrFun ih x)
  | exp f ih =>
    funext x
    exact congrArg Complex.exp (congrFun ih x)
  | differentiate slot f ih =>
    funext x
    change complexIndependentJet [slot] (f.eval _) x =
      complexIndependentJet [slot] ((polyToBaseFormula A p f).eval v_base) x
    rw [ih]

private theorem polyToBaseFormula_regularAt (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula (polyOrdinaryTerminalCore A p))
    (v_base : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (polyToBaseFormula A p f).RegularAt v_base x →
      f.RegularAt (fun a => v_base (polyToBaseAtom A p a)) x := by
  induction f with
  | constant _ => exact id
  | coordinate _ => exact id
  | atom _ => exact id
  | add _ _ ihf ihg =>
    rintro ⟨hf, hg⟩
    exact ⟨ihf hf, ihg hg⟩
  | mul _ _ ihf ihg =>
    rintro ⟨hf, hg⟩
    exact ⟨ihf hf, ihg hg⟩
  | inv f ih =>
    rintro ⟨hf, hne⟩
    refine ⟨ih hf, ?_⟩
    rwa [polyToBaseFormula_eval]
  | exp _ ih => exact ih
  | differentiate _ _ ih => exact ih

/-- Transport a `FormulaEvaluation` of a non-raw formula from `E_base` to
`M.evaluateOverlay hMO E_base`, preserving `.jet` definitionally. -/
def polyFormulaEvaluationOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    {S Q_base : PacketRequest m n k b}
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare S).Refines Q_base)
    {T : PacketTest F n b Q_base} (E_base : PacketEvaluation C T)
    {f : PacketFormula (polyOrdinaryTerminalCore A p)}
    {f_base : PacketFormula C}
    (hf : PolyIsNonRawFormula f)
    (heq : polyToBaseFormula A p f = f_base)
    {D_set : Set ℂ}
    (F_base : FormulaEvaluation E_base f_base D_set) :
    FormulaEvaluation
      ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay hMO E_base)
      f D_set where
  atom_domains a ha := by
    subst heq
    have hnoraw := polyIsNonRawAtom_of_mem_atoms hf a ha
    have hmem := polyToBaseAtom_mem_atoms A p f ha
    cases a with
    | raw _ _ => exact False.elim hnoraw
    | backgroundRaw l sign α => exact F_base.atom_domains (.backgroundRaw l sign α) hmem
    | background sign j l =>
      let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
      exact fun _ hz => T.mem_weaken_domain_of_backstep
        (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl
        (F_base.atom_domains (.background sign j l) hmem hz)
    | logarithm sign j l =>
      let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
      exact fun _ hz => T.mem_weaken_domain_of_backstep
        (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl
        (F_base.atom_domains (.logarithm sign j l) hmem hz)
    | cutoff c => exact F_base.atom_domains (.cutoff c) hmem
  jet := F_base.jet
  local_formula z hz := by
    subst heq
    obtain ⟨W, v_base, hWopen, hzW, hrep, hreg, hjet⟩ := F_base.local_formula z hz
    refine ⟨W, fun a => v_base (polyToBaseAtom A p a),
      hWopen, hzW, ?_, ?_, ?_⟩
    · intro a ha
      have hnoraw := polyIsNonRawAtom_of_mem_atoms hf a ha
      have hmem := polyToBaseAtom_mem_atoms A p f ha
      cases a with
      | raw _ _ => exact False.elim hnoraw
      | backgroundRaw l sign α => exact hrep (.backgroundRaw l sign α) hmem
      | background sign j l => exact hrep (.background sign j l) hmem
      | logarithm sign j l => exact hrep (.logarithm sign j l) hmem
      | cutoff c => exact hrep (.cutoff c) hmem
    · intro x hx
      exact polyToBaseFormula_regularAt A p f v_base x (hreg x hx)
    · intro word
      rw [polyToBaseFormula_eval]
      exact hjet word

theorem polyToBaseFormula_sum (A : PacketTuple C s) (p : PacketPolynomial s)
    (fs : List (PacketFormula (polyOrdinaryTerminalCore A p))) :
    polyToBaseFormula A p (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map (polyToBaseFormula A p)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (polyToBaseFormula A p f).add
      (polyToBaseFormula A p (PacketFormula.sum fs)) =
      (polyToBaseFormula A p f).add
      (PacketFormula.sum (fs.map (polyToBaseFormula A p)))
    rw [ih]

theorem polyToBaseFormula_backgroundTransition (A : PacketTuple C s)
    (p : PacketPolynomial s)
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    polyToBaseFormula A p (PacketFormula.backgroundTransition l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
    polyToBaseFormula, polyToBaseAtom, polyToBaseFormula_sum, List.map_map]
  rfl

theorem polyIsNonRawFormula_sum {C' : PacketCore Tag F n b}
    (fs : List (PacketFormula C')) (hfs : ∀ f ∈ fs, PolyIsNonRawFormula f) :
    PolyIsNonRawFormula (PacketFormula.sum fs) := by
  induction fs with
  | nil => exact trivial
  | cons f fs ih =>
    exact ⟨hfs f List.mem_cons_self, ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))⟩

theorem polyIsNonRawFormula_backgroundTransition (A : PacketTuple C s)
    (p : PacketPolynomial s)
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    PolyIsNonRawFormula
      (PacketFormula.backgroundTransition
        (C := polyOrdinaryTerminalCore A p) l sign j terms) := by
  refine ⟨trivial, trivial, ?_⟩
  apply polyIsNonRawFormula_sum
  intro f hf
  rcases List.mem_map.mp hf with ⟨a, _, rfl⟩
  exact ⟨⟨trivial, trivial⟩, trivial⟩

/-- Merged threshold combining `B_base.threshold` and a raw-side threshold. -/
def polyMergedThreshold
    {Q_base : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q_base ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (rawThreshold : RateThreshold m) : RateThreshold m :=
  ⟨B_base.threshold.comparisons ++ rawThreshold.comparisons⟩

theorem polyMergedThreshold_ready_base
    {Q_base : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q_base ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (rawThreshold : RateThreshold m)
    {P : FreePath F} {u : ℝ}
    (hr : (polyMergedThreshold B_base rawThreshold).Ready P u) :
    B_base.threshold.Ready P u :=
  fun e he => hr e (List.mem_append_left _ he)

theorem polyMergedThreshold_ready_raw
    {Q_base : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q_base ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (rawThreshold : RateThreshold m)
    {P : FreePath F} {u : ℝ}
    (hr : (polyMergedThreshold B_base rawThreshold).Ready P u) :
    rawThreshold.Ready P u :=
  fun e he => hr e (List.mem_append_right _ he)

/-- Transport `UniformBackgroundTransition` from `B_base` to `M.evaluateOverlay hMO E_base`. -/
def polyBackgroundTransitionOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    {S Q_base : PacketRequest m n k b}
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare S).Refines Q_base)
    (ι : Type) (A_base : ControlledPacketTests F b Q_base ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H_thresh : RateThreshold m)
    {C0 : ℝ} (hC0 : B_base.constant ≤ C0)
    (hReady : ∀ (i : ι) (z : ℂ),
      H_thresh.Ready (A_base.test i).path z.re →
        B_base.threshold.Ready (A_base.test i).path z.re)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (S.overlay Q_base).transitions) (hmt : t.Matches sign j 0) :
    let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
    let href := PacketRequest.overlay_refines_right ((M.refines S).trans hMO)
    UniformBackgroundTransition
      (A_base.weaken href rfl)
      (fun i => M.evaluateOverlay hMO (E_base i))
      l sign j t.budget H_thresh C0 :=
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let href := PacketRequest.overlay_refines_right ((M.refines S).trans hMO)
  let T_bg := B_base.background_transition l sign j t (href.2.2.2.2.2.2.1 t ht) hmt
  { truncation := T_bg.truncation
    truncation_terms := T_bg.truncation_terms
    cutoff_positive := T_bg.cutoff_positive
    evaluation := fun i =>
      polyFormulaEvaluationOfBase A evalMap p hMO (E_base i)
        (polyIsNonRawFormula_backgroundTransition A p l sign j
          T_bg.truncation.terms.toList)
        (polyToBaseFormula_backgroundTransition A p l sign j
          T_bg.truncation.terms.toList)
        ((T_bg.evaluation i).restrict (fun z hz => ⟨(A_base.test i).weaken_fringe_subset href hz.1, hz.2.1, hReady i z hz.2.2⟩))
    estimate := fun i word hw z hz =>
      (T_bg.estimate i word (href.2.2.1 hw) z ⟨(A_base.test i).weaken_fringe_subset href hz.1, hz.2.1, hReady i z hz.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hC0 (Real.exp_nonneg _))
    zero_child := fun i h word hw z hz =>
      T_bg.zero_child i h word (href.2.2.1 hw) z ⟨(A_base.test i).weaken_fringe_subset href hz.1, hz.2.1, hReady i z hz.2.2⟩ }

/-- Whether input index `e` appears syntactically in `q : PacketPolynomial s`. -/
def _root_.Hilbert16.Blueprint.PacketPolynomial.UsesInput {s : ℕ} (e : Fin s) :
    PacketPolynomial s → Prop
  | .constant _ => False
  | .input e' => e = e'
  | .add f g => f.UsesInput e ∨ g.UsesInput e
  | .mul f g => f.UsesInput e ∨ g.UsesInput e

/-- Recursive evaluation of `(polyRawFamily A q).raw sign ⟨d, π⟩` on a
single domain `D_room` from input evaluations supplied on all prefixes `β` in
`polyRawSourcePrefixes A sign q d π`. -/
def polyRawScopedEval (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1))
    {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
    (D_room : Set ℂ) (L : Tag) (P : Space d.val → Prop)
    (E_in : ∀ (e : Fin s) (β : Space d.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨d, β⟩) D_room T.input)
    (hL : ∀ (e : Fin s) (β : Space d.val) (hβ : P β), (E_in e β hβ).lift = L) :
    (q : PacketPolynomial s) → (π : Space d.val) →
    (∀ β ∈ polyRawSourcePrefixes A sign q d π, P β) →
    Σ' (Eval : LiftedEvaluation ((polyRawFamily A q).raw sign ⟨d, π⟩) D_room T.input),
      Eval.lift = L
  | .constant c, π, hπ =>
      have hπ0 : P π := hπ π (Finset.mem_singleton_self π)
      ⟨liftedEvaluation_restrict
        (polyRawConst_liftedEvaluation (A := A) c sign ⟨d, π⟩ (fun _ => D_room)
          (fun e => E_in e π hπ0) L (fun e => hL e π hπ0))
        (Set.subset_iInter fun _ => Set.Subset.rfl), rfl⟩
  | .input e, π, hπ =>
      have hπ0 : P π := hπ π (Finset.mem_singleton_self π)
      ⟨liftedEvaluation_restrict
        (polyRawEval_input_liftedEvaluation (A := A) e sign ⟨d, π⟩ (fun _ => D_room)
          (fun e' => E_in e' π hπ0) L (fun e' => hL e' π hπ0))
        (Set.subset_iInter fun _ => Set.Subset.rfl), rfl⟩
  | .add f g, π, hπ =>
      let Rf := polyRawScopedEval A sign d T D_room L P E_in hL f π
        (fun β hβ => hπ β (Finset.mem_union_left _ hβ))
      let Rg := polyRawScopedEval A sign d T D_room L P E_in hL g π
        (fun β hβ => hπ β (Finset.mem_union_right _ hβ))
      ⟨liftedEvaluation_restrict
        (liftedAdd_liftedEvaluation (T := T)
          ((polyRawFamily A f).raw sign ⟨d, π⟩)
          ((polyRawFamily A g).raw sign ⟨d, π⟩)
          D_room D_room Rf.1 Rg.1 (Rf.2.trans Rg.2.symm))
        (Set.subset_inter Set.Subset.rfl Set.Subset.rfl), Rf.2⟩
  | .mul f g, π, hπ =>
      let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π =>
        polyRawScopedEval A sign d T D_room L P E_in hL f fib.val.1
          (fun β hβ => hπ β (Finset.mem_biUnion.mpr
            ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
      let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π =>
        polyRawScopedEval A sign d T D_room L P E_in hL g fib.val.2
          (fun β hβ => hπ β (Finset.mem_biUnion.mpr
            ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
      ⟨rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g) sign d π
        D_room T.input L (fun fib => (left fib).1) (fun fib => (right fib).1)
        (fun fib => (left fib).2) (fun fib => (right fib).2), rfl⟩

/-- Recursive log-jet bound for `polyRawScopedEval`, requiring input bounds only
at active inputs `q.UsesInput e`, source prefixes `P β`, and sublists `u.Sublist W`,
with fiber cardinalities bounded by `polyMaxFiberCard A sign q d π ≤ Nf`. -/
theorem polyRawScopedEval_jet_logLe (A : PacketTuple C s) (sign : Bool) (d : Fin (m + 1))
    {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
    (D_room : Set ℂ) (L : Tag) (P : Space d.val → Prop)
    (E_in : ∀ (e : Fin s) (β : Space d.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨d, β⟩) D_room T.input)
    (hL : ∀ (e : Fin s) (β : Space d.val) (hβ : P β), (E_in e β hβ).lift = L)
    (Blin Nf : ℝ) (K : ℕ) (hBin0 : 0 ≤ Blin) (hNf0 : 0 ≤ Nf)
    (z : ℂ) (hz : z ∈ D_room)
    (W : List (ComplexDerivativeSlot (n + k)))
    (q : PacketPolynomial s)
    (hBin : ∀ (e : Fin s), q.UsesInput e → ∀ (β : Space d.val) (hβ : P β)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist W → logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin) :
    ∀ (π : Space d.val)
      (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q d π, P β),
      (polyMaxFiberCard A sign q d π : ℝ) ≤ Nf →
      ∀ (w : List (ComplexDerivativeSlot (n + k))),
      w.Sublist W → w.length ≤ K →
      logPlusNorm ((polyRawScopedEval A sign d T D_room L P E_in hL q π hπ).1.jet w z) ≤
        polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) q := by
  induction q with
  | constant c =>
    intro π hπ _ w _ _
    have hjet : (polyRawScopedEval A sign d T D_room L P E_in hL (.constant c) π hπ).1.jet w z =
        (if w = [] then (if π = 0 then c else 0) else 0) := rfl
    have hz0 : logPlusNorm (0 : ℂ) = 0 := by
      simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
    rw [hjet]
    simp only [polyRawLogBound]
    by_cases hnil : w = []
    · subst hnil
      simp only [ite_true]
      by_cases hπ0 : π = 0
      · simp [hπ0]
      · simp [hπ0, hz0, logPlusNorm_nonneg c]
    · simp [hnil, hz0, logPlusNorm_nonneg c]
  | input e =>
    intro π hπ _ w hsubW _
    have hjet : (polyRawScopedEval A sign d T D_room L P E_in hL (.input e) π hπ).1.jet w z =
        (E_in e π (hπ π (Finset.mem_singleton_self π))).jet w z := rfl
    rw [hjet]
    simp only [polyRawLogBound]
    exact hBin e rfl π (hπ π (Finset.mem_singleton_self π)) w hsubW
  | add f g ihf ihg =>
    intro π hπ hNf w hsubW hw
    have hf_in : ∀ e, f.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin :=
      fun e he => hBin e (Or.inl he)
    have hg_in : ∀ e, g.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin :=
      fun e he => hBin e (Or.inr he)
    have hf_Nf : (polyMaxFiberCard A sign f d π : ℝ) ≤ Nf :=
      (Nat.cast_le.mpr (le_max_left _ _)).trans hNf
    have hg_Nf : (polyMaxFiberCard A sign g d π : ℝ) ≤ Nf :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans hNf
    have hadd : (polyRawScopedEval A sign d T D_room L P E_in hL (.add f g) π hπ).1.jet w z =
        (polyRawScopedEval A sign d T D_room L P E_in hL f π
          (fun β hβ => hπ β (Finset.mem_union_left _ hβ))).1.jet w z +
        (polyRawScopedEval A sign d T D_room L P E_in hL g π
          (fun β hβ => hπ β (Finset.mem_union_right _ hβ))).1.jet w z := rfl
    rw [hadd]
    simp only [polyRawLogBound]
    have h1 := logPlusNorm_add_le
      ((polyRawScopedEval A sign d T D_room L P E_in hL f π
        (fun β hβ => hπ β (Finset.mem_union_left _ hβ))).1.jet w z)
      ((polyRawScopedEval A sign d T D_room L P E_in hL g π
        (fun β hβ => hπ β (Finset.mem_union_right _ hβ))).1.jet w z)
    have h2 := ihf hf_in π (fun β hβ => hπ β (Finset.mem_union_left _ hβ)) hf_Nf w hsubW hw
    have h3 := ihg hg_in π (fun β hβ => hπ β (Finset.mem_union_right _ hβ)) hg_Nf w hsubW hw
    have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ) hBin0 hNf0 hNs0 f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ) hBin0 hNf0 hNs0 g
    have hmax : max
        (logPlusNorm ((polyRawScopedEval A sign d T D_room L P E_in hL f π
          (fun β hβ => hπ β (Finset.mem_union_left _ hβ))).1.jet w z))
        (logPlusNorm ((polyRawScopedEval A sign d T D_room L P E_in hL g π
          (fun β hβ => hπ β (Finset.mem_union_right _ hβ))).1.jet w z)) ≤
        polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
          polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g :=
      max_le (le_add_of_le_of_nonneg h2 hBg) (le_add_of_nonneg_of_le hBf h3)
    linarith
  | mul f g ihf ihg =>
    intro π hπ hNf w hsubW hw
    have hf_in : ∀ e, f.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin :=
      fun e he => hBin e (Or.inl he)
    have hg_in : ∀ e, g.UsesInput e → ∀ β (hβ : P β) u, u.Sublist W →
        logPlusNorm ((E_in e β hβ).jet u z) ≤ Blin :=
      fun e he => hBin e (Or.inr he)
    let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π =>
      polyRawScopedEval A sign d T D_room L P E_in hL f fib.val.1
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
    let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π =>
      polyRawScopedEval A sign d T D_room L P E_in hL g fib.val.2
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
    have hmul : (polyRawScopedEval A sign d T D_room L P E_in hL (.mul f g) π hπ).1.jet w z =
        (rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g) sign d π
          D_room T.input L (fun fib => (left fib).1) (fun fib => (right fib).1)
          (fun fib => (left fib).2) (fun fib => (right fib).2)).jet w z := rfl
    have hle := rawProductEvaluation_jet_logLe (A := polyRawFamily A f)
      (B := polyRawFamily A g) sign d π D_room T.input L
      (fun fib => (left fib).1) (fun fib => (right fib).1)
      (fun fib => (left fib).2) (fun fib => (right fib).2) w z hz
    have hNs0 : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hBf := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ) hBin0 hNf0 hNs0 f
    have hBg := polyRawLogBound_nonneg Blin Nf ((2 ^ K : ℕ) : ℝ) hBin0 hNf0 hNs0 g
    let S_fib := rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign d π
    have hfib_f : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π,
        (polyMaxFiberCard A sign f d fib.val.1 : ℝ) ≤ Nf := by
      intro fib
      have hsup : polyMaxFiberCard A sign f d fib.val.1 ≤
          S_fib.sup (fun fib' =>
            max (polyMaxFiberCard A sign f d fib'.1)
              (polyMaxFiberCard A sign g d fib'.2)) :=
        (le_max_left _ _).trans
          (Finset.le_sup (f := fun fib' : Space d.val × Space d.val =>
            max (polyMaxFiberCard A sign f d fib'.1)
              (polyMaxFiberCard A sign g d fib'.2)) fib.property)
      have hmax : polyMaxFiberCard A sign f d fib.val.1 ≤
          polyMaxFiberCard A sign (.mul f g) d π :=
        hsup.trans (le_max_right _ _)
      exact (Nat.cast_le.mpr hmax).trans hNf
    have hfib_g : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π,
        (polyMaxFiberCard A sign g d fib.val.2 : ℝ) ≤ Nf := by
      intro fib
      have hsup : polyMaxFiberCard A sign g d fib.val.2 ≤
          S_fib.sup (fun fib' =>
            max (polyMaxFiberCard A sign f d fib'.1)
              (polyMaxFiberCard A sign g d fib'.2)) :=
        (le_max_right _ _).trans
          (Finset.le_sup (f := fun fib' : Space d.val × Space d.val =>
            max (polyMaxFiberCard A sign f d fib'.1)
              (polyMaxFiberCard A sign g d fib'.2)) fib.property)
      have hmax : polyMaxFiberCard A sign g d fib.val.2 ≤
          polyMaxFiberCard A sign (.mul f g) d π :=
        hsup.trans (le_max_right _ _)
      exact (Nat.cast_le.mpr hmax).trans hNf
    have hsub : ∀ (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π)
        (qp : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k))),
        qp ∈ wordSplits w →
        logPlusNorm ((left fib).1.jet qp.1 z) + logPlusNorm ((right fib).1.jet qp.2 z) ≤
          polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
            polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g := by
      intro fib qp hq
      have hlen := wordSplits_length w qp hq
      have h1 : qp.1.length ≤ K := by omega
      have h2 : qp.2.length ≤ K := by omega
      have hsub1 : qp.1.Sublist W := ((wordSplits_sublist w qp hq).1).trans hsubW
      have hsub2 : qp.2.Sublist W := ((wordSplits_sublist w qp hq).2).trans hsubW
      exact add_le_add
        (ihf hf_in fib.val.1 _ (hfib_f fib) qp.1 hsub1 h1)
        (ihg hg_in fib.val.2 _ (hfib_g fib) qp.2 hsub2 h2)
    have hlenW : (((wordSplits w).length : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
      rw [wordSplits_card]
      exact Nat.cast_le.mpr (pow_le_pow_right₀ one_le_two hw)
    have hinner : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d π,
        ((wordSplits w).length : ℝ) * Real.log 2 +
          ((wordSplits w).map fun qp =>
            logPlusNorm ((left fib).1.jet qp.1 z) + logPlusNorm ((right fib).1.jet qp.2 z)).sum ≤
        ((2 ^ K : ℕ) : ℝ) * Real.log 2 +
          ((2 ^ K : ℕ) : ℝ) *
            (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
              polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) := by
      intro fib
      have hlenEq : ((((wordSplits w).map fun qp =>
          logPlusNorm ((left fib).1.jet qp.1 z) +
            logPlusNorm ((right fib).1.jet qp.2 z)).length : ℕ) : ℝ) =
          (((wordSplits w).length : ℕ) : ℝ) := by
        rw [List.length_map]
      have hsum := list_sum_le_length_mul _ _
        (fun b hb => by
          obtain ⟨qp, hq, rfl⟩ := List.mem_map.mp hb
          exact hsub fib qp hq)
      rw [hlenEq] at hsum
      have hsplit : ((wordSplits w).length : ℝ) * Real.log 2 ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hlenW real_log_two_nonneg
      have hmap : ((wordSplits w).map fun qp =>
            logPlusNorm ((left fib).1.jet qp.1 z) + logPlusNorm ((right fib).1.jet qp.2 z)).sum ≤
          ((2 ^ K : ℕ) : ℝ) *
            (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
              polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
        hsum.trans (mul_le_mul_of_nonneg_right hlenW (add_nonneg hBf hBg))
      exact add_le_add hsplit hmap
    have houter : ∑ fib ∈ (Finset.univ : Finset (RawProductIndex
          (polyRawFamily A f) (polyRawFamily A g) sign d π)),
          (((wordSplits w).length : ℝ) * Real.log 2 +
            ((wordSplits w).map fun qp =>
              logPlusNorm ((left fib).1.jet qp.1 z) +
                logPlusNorm ((right fib).1.jet qp.2 z)).sum) ≤
        ((Finset.univ : Finset (RawProductIndex
          (polyRawFamily A f) (polyRawFamily A g) sign d π)).card : ℝ) *
          (((2 ^ K : ℕ) : ℝ) * Real.log 2 +
            ((2 ^ K : ℕ) : ℝ) *
              (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
                polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g)) := by
      have h2 := Finset.sum_le_sum
        (fun fib (_ : fib ∈ (Finset.univ : Finset (RawProductIndex
          (polyRawFamily A f) (polyRawFamily A g) sign d π))) => hinner fib)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    have hcardU : (((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign d π)).card : ℕ) : ℝ) ≤ Nf := by
      rw [Finset.card_univ, Fintype.card_coe]
      exact (Nat.cast_le.mpr (le_max_left _ _)).trans hNf
    have hC0 : 0 ≤ ((2 ^ K : ℕ) : ℝ) * Real.log 2 +
        ((2 ^ K : ℕ) : ℝ) *
          (polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) f +
            polyRawLogBound Blin Nf ((2 ^ K : ℕ) : ℝ) g) :=
      add_nonneg (mul_nonneg hNs0 real_log_two_nonneg)
        (mul_nonneg hNs0 (add_nonneg hBf hBg))
    have hlead : ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign d π)).card : ℝ) * Real.log 2 ≤ Nf * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcardU real_log_two_nonneg
    have hrest := houter.trans (mul_le_mul_of_nonneg_right hcardU hC0)
    rw [hmul]
    simp only [polyRawLogBound]
    exact hle.trans (add_le_add hlead hrest)

section ScopedPolynomialRoom

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
  (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare W).Refines Q)
  {T : PacketTest F n b Q} (E : PacketEvaluation C T)

/-- The input evaluations on the common finite preparation use the original
chart and the same independent variables.
Source: 04-calculus.tex:46–77,95–109,245–313. -/
abbrev polyOperandEvaluation (e : Fin s) :=
  let R := polyOrdinarySourceRequest A p (polyTransitionClosure A p W)
  let P := commonSourcePreparation { A with evaluationMap := evalMap } R
  (evalMap e).evaluateOverlay ((P.source e).trans hMO) E

/-- The subpolynomials are evaluated together on the open intersection of
the operand domains for this sign and band.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
def polyOperandBand (sign : Bool) (j : Fin m) : Set ℂ :=
  let R := polyOrdinarySourceRequest A p (polyTransitionClosure A p W)
  (T.geometry.room sign j).domain ∩
    ⋂ e : Fin s, ⋂ label ∈ R.labels,
      if label.1 = sign ∧ label.2.1 = j.castSucc then
        (polyOperandEvaluation A evalMap p W Q hMO E e).domain label.1 label.2
      else Set.univ

/-- Project any one of the prepared input occurrences.
Source: 04-calculus.tex:95–109,245–313. -/
theorem polyOperandBand_subset (sign : Bool) (j : Fin m) (e : Fin s) (β : Space j.val)
    (hβ : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels) :
    polyOperandBand A evalMap p W Q hMO E sign j ⊆
      (polyOperandEvaluation A evalMap p W Q hMO E e).domain sign ⟨j.castSucc, β⟩ := by
  intro z hz
  have h := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 e) _) hβ
  simpa using h

/-- The selected operands are read at the main occurrences of this preparation.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
def PolyOperandReadsAt (z : ℂ) : Prop :=
  ∀ (e : Fin s) sign α, T.MainDemandAt
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)) sign α z →
    z ∈ (polyOperandEvaluation A evalMap p W Q hMO E e).domain sign α

/-- The common representative domain contains every below-side point
at which the original family covers these input labels.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyOperandBand_mem (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).belowSide)
    (covered : PolyOperandReadsAt A evalMap p W Q hMO E z) :
    z ∈ polyOperandBand A evalMap p W Q hMO E sign j := by
  refine ⟨hz.1, Set.mem_iInter.mpr fun e => Set.mem_iInter.mpr fun label =>
    Set.mem_iInter.mpr fun hl => ?_⟩
  rcases label with ⟨s', d, β⟩
  split
  · rename_i h
    change s' = sign ∧ d = j.castSucc at h
    obtain ⟨hs, hd⟩ := h
    subst s' d
    exact covered e sign _ (Or.inl ⟨j, β, rfl, hl, hz⟩)
  · exact Set.mem_univ _

end ScopedPolynomialRoom

/-- Pointwise jet expansion of `rawProductEvaluation` as a finite sum over
`RawProductIndex` and `wordSplits`. -/
theorem rawProductEvaluation_jet_eq
    {A B : RawCoefficientFamily Tag m n k b} (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (D : Set ℂ)
    (input : ℂ → ComplexSpace (n + k)) (lift : Tag)
    (left : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (A.raw sign ⟨d, p.val.1⟩) D input)
    (right : ∀ p : RawProductIndex A B sign d μ,
      LiftedEvaluation (B.raw sign ⟨d, p.val.2⟩) D input)
    (hleft : ∀ p, (left p).lift = lift) (hright : ∀ p, (right p).lift = lift)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) (hz : z ∈ D) :
    (rawProductEvaluation A B sign d μ D input lift left right hleft hright).jet w z =
      ∑ p : RawProductIndex A B sign d μ,
        (((wordSplits w).map fun q =>
          (left p).jet q.1 z * (right p).jet q.2 z).sum) := by
  classical
  set E := rawProductEvaluation A B sign d μ D input lift left right hleft hright with hE
  have hElift : E.lift = lift := rfl
  obtain ⟨W, R, _, hzW, htagR, hrepR⟩ := E.locally_represented z hz
  obtain ⟨hzdom, hjetR⟩ := hrepR z ⟨hzW, hz⟩
  set F : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y with hFdef
  set G : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y with hGdef
  have hval : RawProductRepresentative.value R
      = fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y := rfl
  have hRopen : IsOpen R.domain := R.domain_open
  have hzdomR : input z ∈ R.domain := hzdom
  have hRlift : R.lift = E.lift := htagR
  have hFsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (F p) R.domain := by
    intro p
    exact (((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).1))
  have hGsmooth : ∀ p : RawProductIndex A B sign d μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (G p) R.domain := by
    intro p
    exact (((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)).mono
      (fun x hx => ((R.mem_domain x).mp hx p).2))
  have hFdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (F p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hFsmooth p) u y hy
  have hGdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (G p)) y :=
    fun p u y hy => smooth_jets_differentiable _ _ hRopen (hGsmooth p) u y hy
  have hsum : ∀ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
      ∀ (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ
        (complexIndependentJet u (fun z => F p z * G p z)) y := by
    intro p _ u y hy
    have hident : ∀ z ∈ R.domain, complexIndependentJet u (fun w => F p w * G p w) z
        = (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum) :=
      fun z hz => complexIndependentJet_mul_all_explicit u (F p) (G p) R.domain hRopen
        (hFdiff p) (hGdiff p) z hz
    have hdiff : DifferentiableAt ℝ (fun z => (((wordSplits u).map fun q =>
        complexIndependentJet q.1 (F p) z
        * complexIndependentJet q.2 (G p) z).sum)) y :=
      differentiableAt_list_sum_indexed (wordSplits u) (fun q =>
        (fun z => complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z)) y (by
        intro a _
        exact ((hFdiff p a.1 y hy).mul (hGdiff p a.2 y hy)))
    have hnear : (fun z => complexIndependentJet u (fun w => F p w * G p w) z)
        =ᶠ[𝓝 y] (fun z => (((wordSplits u).map fun q =>
          complexIndependentJet q.1 (F p) z
          * complexIndependentJet q.2 (G p) z).sum)) := by
      filter_upwards [hRopen.mem_nhds hy] with z hz using hident z hz
    exact hdiff.congr_of_eventuallyEq hnear
  have hident := complexIndependentJet_finsum
    (Finset.univ : Finset (RawProductIndex A B sign d μ))
    (fun p y => F p y * G p y) R.domain hRopen hsum w (input z) hzdomR
  have hagreeL : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (F p) (input z) = (left p).jet u z := by
    intro p u
    obtain ⟨WL, rL, _, hzWL, htagL, hrepL⟩ := (left p).locally_represented z hz
    obtain ⟨hzdomL, hjetL⟩ := hrepL z ⟨hzWL, hz⟩
    have hmemL : input z ∈ (A.raw sign ⟨d, p.val.1⟩).domain (R.left p) :=
      ((R.mem_domain (input z)).mp hzdomR p).1
    have e1 : (left p).jet u z
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      hjetL u
    have e2 : complexIndependentJet u (F p) (input z)
        = complexIndependentJet u ((A.raw sign ⟨d, p.val.1⟩).value rL) (input z) :=
      representative_jet_eq _ ⟨R.left p, hmemL, (R.left_lift p).trans hRlift⟩
        ⟨rL, hzdomL, htagL.trans ((hleft p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hagreeR : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))),
      complexIndependentJet u (G p) (input z) = (right p).jet u z := by
    intro p u
    obtain ⟨WR, rR, _, hzWR, htagR', hrepR'⟩ := (right p).locally_represented z hz
    obtain ⟨hzdomR', hjetR'⟩ := hrepR' z ⟨hzWR, hz⟩
    have hmemR : input z ∈ (B.raw sign ⟨d, p.val.2⟩).domain (R.right p) :=
      ((R.mem_domain (input z)).mp hzdomR p).2
    have e1 : (right p).jet u z
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      hjetR' u
    have e2 : complexIndependentJet u (G p) (input z)
        = complexIndependentJet u ((B.raw sign ⟨d, p.val.2⟩).value rR) (input z) :=
      representative_jet_eq _ ⟨R.right p, hmemR, (R.right_lift p).trans hRlift⟩
        ⟨rR, hzdomR', htagR'.trans ((hright p).trans hElift.symm)⟩ u
    exact e2.trans e1.symm
  have hLHS : E.jet w z
      = complexIndependentJet w
        (fun y => ∑ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)), F p y * G p y)
        (input z) := by
    have h : E.jet w z
        = complexIndependentJet w (RawProductRepresentative.value R) (input z) :=
      hjetR w
    rw [hval] at h
    exact h
  rw [hLHS, hident]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [complexIndependentJet_mul_all_explicit w (F p) (G p) R.domain hRopen
    (hFdiff p) (hGdiff p) (input z) hzdomR]
  simp only [hagreeL, hagreeR]

private theorem expJetSplit_ne_nil {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d)))
    {vs : List (List (ComplexDerivativeSlot d))}
    (hvs : vs ∈ expJetSplit s₀ us) :
    vs ≠ [] := by
  cases us with
  | nil => cases hvs
  | cons u us =>
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    rcases hvs with rfl | ⟨rest, _, rfl⟩ <;> simp

private theorem expJetForm_cons_ne_nil {d : ℕ} (s₀ : ComplexDerivativeSlot d)
    (ss : List (ComplexDerivativeSlot d))
    {p : ℂ × List (List (ComplexDerivativeSlot d))}
    (hp : p ∈ expJetForm (s₀ :: ss)) :
    p.2 ≠ [] := by
  simp only [expJetForm, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_singleton] at hp
  obtain ⟨⟨c, us⟩, _, hp⟩ := hp
  rcases hp with ⟨vs, hvs, rfl⟩ | rfl
  · exact expJetSplit_ne_nil s₀ us hvs
  · simp

/-- At child exponent `0`, `transitionWeightJet` is `1` at the empty word and `0`
at every non-empty word. -/
theorem transitionWeightJet_zero {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (q₁ : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionWeightJet E sign j 0 q₁ z = if q₁ = [] then 1 else 0 := by
  cases q₁ with
  | nil =>
    simp [transitionWeightJet, expJetForm]
  | cons s₀ ss =>
    simp only [reduceCtorEq, ite_false]
    unfold transitionWeightJet
    have hsum : ((expJetForm (s₀ :: ss)).map fun p =>
        p.1 * ((p.2.map fun u => -((0 : ℝ) : ℂ) * expScaleJet E sign j u z).prod)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hne := expJetForm_cons_ne_nil s₀ ss hp
      cases hp2 : p.2 with
      | nil => exact (hne hp2).elim
      | cons u₀ us =>
        simp
    rw [hsum, zero_mul]

/-- Leibniz convolution with `if qp.1 = [] then 1 else 0` reproduces `f w`. -/
theorem wordSplits_sum_ite_fst_nil {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f : List (ComplexDerivativeSlot d) → ℂ) :
    ((wordSplits w).map fun qp => (if qp.1 = [] then (1 : ℂ) else 0) * f qp.2).sum = f w := by
  induction w generalizing f with
  | nil =>
    simp [wordSplits]
  | cons slot rest ih =>
    simp only [wordSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have hleft : ((wordSplits rest).map fun x : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d) =>
        (if (slot :: x.1) = [] then (1 : ℂ) else 0) * f x.2).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      simp
    rw [hleft, zero_add]
    exact ih (fun u => f (slot :: u))

/-- Leibniz convolution with `transitionWeightJet E sign j 0` reproduces `f w`. -/
theorem wordSplits_transitionWeightJet_zero {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (f : List (ComplexDerivativeSlot (n + k)) → ℂ) :
    ((wordSplits w).map fun qp =>
      transitionWeightJet E sign j 0 qp.1 z * f qp.2).sum = f w := by
  have hcongr : ((wordSplits w).map fun qp =>
      transitionWeightJet E sign j 0 qp.1 z * f qp.2) =
      ((wordSplits w).map fun qp => (if qp.1 = [] then (1 : ℂ) else 0) * f qp.2) := by
    apply List.map_congr_left
    intro qp _
    rw [transitionWeightJet_zero]
  rw [hcongr, wordSplits_sum_ite_fst_nil]

theorem polyTerminalCoefficient_constant_value (A : PacketTuple C s) (c : ℂ)
    (sign : Bool) (ν : Space m) (x : ComplexSpace n) :
    (polyTerminalCoefficient A (.constant c) sign ν).value x =
      if ν = 0 then c else 0 := rfl

theorem castLeaf_eq_zero_iff (α : PacketLabel m) (h : α.1.val = m) :
    castLeaf α h = 0 ↔ α.2 = 0 := by
  constructor
  · intro h0
    funext i
    have hi := congrFun h0 (Fin.cast h i)
    simpa [castLeaf] using hi
  · intro h0
    funext i
    have hi := congrFun h0 (Fin.cast h.symm i)
    simpa [castLeaf] using hi

/-- On `E.domain sign α`, every terminal leaf raw jet (`h : α.1.val = m`) of
`polyOrdinaryTerminalCore A p` equals the independent jet of `polyTerminalCoefficient A p`. -/
theorem polyOrdinaryTerminal_leaf_jet_eq (A : PacketTuple C s) (p : PacketPolynomial s)
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    (E : PacketEvaluation (polyOrdinaryTerminalCore A p) T)
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ E.domain sign α) :
    (E.raw sign α).jet word z =
      complexIndependentJet word
        (fun y => (polyTerminalCoefficient A p sign (castLeaf α h)).value (ordinaryProjection y))
        (T.input z) := by
  obtain ⟨r⟩ := (E.raw sign α).sample_representative hz
  rw [evaluation_jet_at_representative (E.raw sign α) hz r word]
  have hraw : (polyOrdinaryTerminalCore A p).raw sign α =
      ordinaryLifted Tag k (polyTerminalCoefficient A p sign (castLeaf α h)) :=
    dite_eq_left h
  have hval : ((polyOrdinaryTerminalCore A p).raw sign α).value r.representative =
      fun y => (polyTerminalCoefficient A p sign (castLeaf α h)).value (ordinaryProjection y) := by
    funext y
    exact raw_value_of_eq hraw r.representative y
  rw [hval]

/-- `expScaleJet` depends only on the current-band logarithm jets `(E.logarithm sign j j).jet`. -/
theorem expScaleJet_congr_logarithm {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {C₁ C₂ : PacketCore Tag F n b}
    (E₁ : PacketEvaluation C₁ T₁) (E₂ : PacketEvaluation C₂ T₂)
    (sign : Bool) (j : Fin m) (z : ℂ)
    (hlog : ∀ u, (E₁.logarithm sign j j).jet u z = (E₂.logarithm sign j j).jet u z)
    (u : List (ComplexDerivativeSlot (n + k))) :
    expScaleJet E₁ sign j u z = expScaleJet E₂ sign j u z := by
  unfold expScaleJet
  rw [hlog []]
  congr 1
  apply list_sum_congr
  intro p _
  congr 1
  congr 1
  apply List.map_congr_left
  intro u' _
  exact hlog u'

/-- `transitionWeightJet` depends only on the current-band logarithm jets
`(E.logarithm sign j j).jet`. -/
theorem transitionWeightJet_congr_logarithm {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {C₁ C₂ : PacketCore Tag F n b}
    (E₁ : PacketEvaluation C₁ T₁) (E₂ : PacketEvaluation C₂ T₂)
    (sign : Bool) (j : Fin m) (c : ℝ) (q₁ : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hlog : ∀ u, (E₁.logarithm sign j j).jet u z = (E₂.logarithm sign j j).jet u z) :
    transitionWeightJet E₁ sign j c q₁ z = transitionWeightJet E₂ sign j c q₁ z := by
  unfold transitionWeightJet
  rw [hlog []]
  congr 1
  apply list_sum_congr
  intro p _
  congr 1
  congr 1
  apply List.map_congr_left
  intro u _
  rw [expScaleJet_congr_logarithm E₁ E₂ sign j z hlog u]

/-- Any `PreparedPacketEvaluationMap` preserving `logarithm` preserves all
logarithm jets on `(T_base.geometry.room sign j).domain`. -/
theorem evaluateWeaken_logarithm_jet_eq {D_core : PacketCore Tag F n b}
    (M : LooseEvaluationMap C D_core) (hlog : D_core.logarithm = C.logarithm)
    {S_in Q_base : PacketRequest m n k b}
    (h_in : (M.prepare S_in).Refines Q_base)
    {T_base : PacketTest F n b Q_base} (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j l : Fin m) (u : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room sign j).domain) :
    ((M.evaluateOverlay h_in E_base).logarithm sign j l).jet u z =
      (E_base.logarithm sign j l).jet u z := by
  let E_in := M.evaluateOverlay h_in E_base
  have hfun : D_core.logarithm sign j l = C.logarithm sign j l :=
    congrFun (congrFun (congrFun hlog sign) j) l
  have hlift : (E_in.logarithm sign j l).lift = (E_base.logarithm sign j l).lift := by
    rw [E_in.logarithm_lift, E_base.logarithm_lift]
    exact congrFun (congrFun (M.evaluateOverlay_lift h_in E_base) sign) j
  exact liftedEvaluation_jet_agree_fun hfun (E_in.logarithm sign j l) (E_base.logarithm sign j l)
    hlift rfl z (T_base.mem_weaken_domain_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines S_in).trans h_in)) rfl hz) hz u

/-- Any `PreparedPacketEvaluationMap` preserving `logarithm` preserves
`transitionWeightJet` on `(T_base.geometry.room sign j).domain`. -/
theorem transitionWeightJet_evaluateWeaken_eq {D_core : PacketCore Tag F n b}
    (M : LooseEvaluationMap C D_core) (hlog : D_core.logarithm = C.logarithm)
    {S_in Q_base : PacketRequest m n k b}
    (h_in : (M.prepare S_in).Refines Q_base)
    {T_base : PacketTest F n b Q_base} (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (c : ℝ) (q₁ : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room sign j).domain) :
    transitionWeightJet (M.evaluateOverlay h_in E_base) sign j c q₁ z =
      transitionWeightJet E_base sign j c q₁ z :=
  transitionWeightJet_congr_logarithm (M.evaluateOverlay h_in E_base) E_base sign j c q₁ z
    (fun u => evaluateWeaken_logarithm_jet_eq M hlog h_in E_base sign j j u hz)

/-- Any `LiftedEvaluation` of `(polyRawFamily A q).raw sign (PacketLabel.child j α a)`
at an absent child `a ∉ (polyRawFamily A q).tree.children sign j α` has vanishing
jets on `D_room`. -/
theorem liftedEvaluation_jet_zero_of_absent_raw (A : PacketTuple C s)
    (q : PacketPolynomial s) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (habsent : a ∉ (polyRawFamily A q).tree.children sign j α)
    {D_room : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E_child : LiftedEvaluation ((polyRawFamily A q).raw sign (PacketLabel.child j α a)) D_room input)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ D_room) :
    E_child.jet word z = 0 := by
  obtain ⟨r⟩ := E_child.sample_representative hz
  rw [evaluation_jet_at_representative E_child hz r word]
  have hopen : IsOpen (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain r.representative) :=
    ((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain_open r.representative
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).value r.representative)
      (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain r.representative) :=
    ((polyRawFamily A q).raw sign (PacketLabel.child j α a)).smooth r.representative
  have hdiff : ∀ u y, y ∈ ((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain r.representative →
      DifferentiableAt ℝ (complexIndependentJet u
        (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).value r.representative)) y :=
    smooth_jets_differentiable _ _ hopen hsmooth
  rw [complexIndependentJet_eventuallyEq word
    (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).value r.representative)
    (fun _ => 0)
    (((polyRawFamily A q).raw sign (PacketLabel.child j α a)).domain r.representative)
    hopen hdiff
    (fun y hy => polyRawFamily_absent A q sign j α a habsent r.representative y hy)
    (input z) r.contains]
  exact congrFun (complexIndependentJet_zero word) (input z)

/-- At the last band `hlast : j.val + 1 = m`, any absent child
`a ∉ (polyRawFamily A q).tree.children sign j α` has identically vanishing
`polyTerminalCoefficient`. -/
theorem polyTerminalCoefficient_zero_of_absent_child (A : PacketTuple C s)
    (q : PacketPolynomial s) (sign : Bool) (j : Fin m) (hlast : j.val + 1 = m)
    (α : Space j.val) (a : ℝ)
    (habsent : a ∉ (polyRawFamily A q).tree.children sign j α) :
    (polyTerminalCoefficient A q sign (castLeaf (PacketLabel.child j α a) hlast)).value =
      fun _ => 0 := by
  funext y
  apply polyTerminalCoefficient_zero_of_absent_leaf A q sign
    (castLeaf (PacketLabel.child j α a) hlast) j hlast
  rw [castLeaf_child j α a hlast, castLeaf_child_prefix j α a hlast]
  exact habsent

theorem sourcePrefixTruncation_terms_subset
    {T₁ T₂ : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (hsub : T₁.children sign j α ⊆ T₂.children sign j α) :
    (sourcePrefixTruncation T₁ sign j α M).terms ⊆
      (sourcePrefixTruncation T₂ sign j α M).terms := by
  intro c hc
  rw [(sourcePrefixTruncation T₁ sign j α M).exact_terms] at hc
  rw [(sourcePrefixTruncation T₂ sign j α M).exact_terms]
  exact ⟨hsub hc.1, hc.2⟩

theorem not_mem_children_of_not_mem_sourcePrefixTruncation
    {T₁ T₂ : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation T₂ sign j α M).terms)
    (hnot : c ∉ (sourcePrefixTruncation T₁ sign j α M).terms) :
    c ∉ T₁.children sign j α := by
  intro hmem
  apply hnot
  rw [(sourcePrefixTruncation T₂ sign j α M).exact_terms] at hc
  rw [(sourcePrefixTruncation T₁ sign j α M).exact_terms]
  exact ⟨hmem, hc.2⟩

theorem ordinaryCoefficient_jet_differentiable {c : ComplexOrdinaryGerm b}
    (O : OrdinaryCoefficient n b c) :
    ∀ u (y : ComplexSpace (n + k)), y ∈ ordinaryProjection ⁻¹' O.domain →
      DifferentiableAt ℝ (complexIndependentJet u (fun x => O.value (ordinaryProjection x))) y :=
  smooth_jets_differentiable _ _ ((ordinaryLifted Unit k O).domain_open ())
    ((ordinaryLifted Unit k O).smooth ())

theorem ordinaryCoefficientAdd_jet_eq {c₁ c₂ : ComplexOrdinaryGerm b}
    (O₁ : OrdinaryCoefficient n b c₁) (O₂ : OrdinaryCoefficient n b c₂)
    (w : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)}
    (hx₁ : ordinaryProjection x ∈ O₁.domain)
    (hx₂ : ordinaryProjection x ∈ O₂.domain) :
    complexIndependentJet w (fun y => (ordinaryCoefficientAdd O₁ O₂).value (ordinaryProjection y)) x =
      complexIndependentJet w (fun y => O₁.value (ordinaryProjection y)) x +
      complexIndependentJet w (fun y => O₂.value (ordinaryProjection y)) x :=
  complexIndependentJet_add_all w
    (fun y => O₁.value (ordinaryProjection y))
    (fun y => O₂.value (ordinaryProjection y))
    (ordinaryProjection ⁻¹' (O₁.domain ∩ O₂.domain))
    ((ordinaryLifted Unit k (ordinaryCoefficientAdd O₁ O₂)).domain_open ())
    (fun u y hy => ordinaryCoefficient_jet_differentiable O₁ u y hy.1)
    (fun u y hy => ordinaryCoefficient_jet_differentiable O₂ u y hy.2)
    x ⟨hx₁, hx₂⟩

theorem ordinaryCoefficientMul_jet_eq {c₁ c₂ : ComplexOrdinaryGerm b}
    (O₁ : OrdinaryCoefficient n b c₁) (O₂ : OrdinaryCoefficient n b c₂)
    (w : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)}
    (hx₁ : ordinaryProjection x ∈ O₁.domain)
    (hx₂ : ordinaryProjection x ∈ O₂.domain) :
    complexIndependentJet w (fun y => (ordinaryCoefficientMul O₁ O₂).value (ordinaryProjection y)) x =
      ((wordSplits w).map fun uv =>
        complexIndependentJet uv.1 (fun y => O₁.value (ordinaryProjection y)) x *
          complexIndependentJet uv.2 (fun y => O₂.value (ordinaryProjection y)) x).sum :=
  complexIndependentJet_mul_all_explicit w
    (fun y => O₁.value (ordinaryProjection y))
    (fun y => O₂.value (ordinaryProjection y))
    (ordinaryProjection ⁻¹' (O₁.domain ∩ O₂.domain))
    ((ordinaryLifted Unit k (ordinaryCoefficientMul O₁ O₂)).domain_open ())
    (fun u y hy => ordinaryCoefficient_jet_differentiable O₁ u y hy.1)
    (fun u y hy => ordinaryCoefficient_jet_differentiable O₂ u y hy.2)
    x ⟨hx₁, hx₂⟩

theorem ordinaryCoefficientSum_jet_eq {ι : Type} [Fintype ι]
    {c : ι → ComplexOrdinaryGerm b}
    (O : ∀ i, OrdinaryCoefficient n b (c i))
    (w : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)}
    (hx : ∀ i, ordinaryProjection x ∈ (O i).domain) :
    complexIndependentJet w (fun y => (ordinaryCoefficientSum O).value (ordinaryProjection y)) x =
      ∑ i : ι,
        complexIndependentJet w (fun y => (O i).value (ordinaryProjection y)) x :=
  complexIndependentJet_finsum Finset.univ
    (fun i y => (O i).value (ordinaryProjection y))
    (ordinaryProjection ⁻¹' (⋂ i, (O i).domain))
    ((ordinaryLifted Unit k (ordinaryCoefficientSum O)).domain_open ())
    (fun i _ u y hy => ordinaryCoefficient_jet_differentiable (O i) u y (Set.mem_iInter.mp hy i))
    w x (Set.mem_iInter.mpr hx)

theorem polyTerminalCoefficient_mul_jet_eq (A : PacketTuple C s)
    (f g : PacketPolynomial s) (sign : Bool) (ν : Space m)
    (w : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)}
    (hx : ordinaryProjection x ∈ (polyTerminalCoefficient A (.mul f g) sign ν).domain) :
    complexIndependentJet w
      (fun y => (polyTerminalCoefficient A (.mul f g) sign ν).value (ordinaryProjection y)) x =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign (Fin.last m) ν,
        ((wordSplits w).map fun uv =>
          complexIndependentJet uv.1
            (fun y => (polyTerminalCoefficient A f sign fib.val.1).value (ordinaryProjection y)) x *
          complexIndependentJet uv.2
            (fun y => (polyTerminalCoefficient A g sign fib.val.2).value (ordinaryProjection y)) x).sum := by
  classical
  let F := polyRawFamily A f
  let G := polyRawFamily A g
  have hmem : ∀ q : RawProductIndex F G sign (Fin.last m) ν,
      ordinaryProjection x ∈ (polyTerminalCoefficient A f sign q.val.1).domain ∧
      ordinaryProjection x ∈ (polyTerminalCoefficient A g sign q.val.2).domain :=
    fun q => Set.mem_iInter.mp hx q
  have hsum := ordinaryCoefficientSum_jet_eq
    (fun q : RawProductIndex F G sign (Fin.last m) ν =>
      ordinaryCoefficientMul
        (polyTerminalCoefficient A f sign q.val.1)
        (polyTerminalCoefficient A g sign q.val.2))
    w (fun q => hmem q)
  have hval : (fun y : ComplexSpace (n + k) =>
      (polyTerminalCoefficient A (.mul f g) sign ν).value (ordinaryProjection y)) =
      (fun y : ComplexSpace (n + k) =>
        (ordinaryCoefficientSum fun q : RawProductIndex F G sign (Fin.last m) ν =>
          ordinaryCoefficientMul
            (polyTerminalCoefficient A f sign q.val.1)
            (polyTerminalCoefficient A g sign q.val.2)).value (ordinaryProjection y)) := rfl
  rw [hval, hsum]
  apply Finset.sum_congr rfl
  intro q _
  exact ordinaryCoefficientMul_jet_eq
    (polyTerminalCoefficient A f sign q.val.1)
    (polyTerminalCoefficient A g sign q.val.2)
    w (hmem q).1 (hmem q).2

theorem polyTerminalCoefficient_input_value_of_mem_children (A : PacketTuple C s)
    (e : Fin s) (sign : Bool) (j : Fin m) (hlast : j.val + 1 = m)
    (α : Space j.val) (a : ℝ)
    (hmem : a ∈ (A.core e).tree.children sign j α) :
    (polyTerminalCoefficient A (.input e) sign (castLeaf (PacketLabel.child j α a) hlast)).value =
      ((A.core e).coefficient sign (castLeaf (PacketLabel.child j α a) hlast)).value := by
  funext y
  have hnot : ¬ (∃ j' : Fin m, j'.val + 1 = m ∧
      (castLeaf (PacketLabel.child j α a) hlast) j' ∉
        (A.core e).tree.children sign j'
          (PacketLabel.takePrefix (castLeaf (PacketLabel.child j α a) hlast) j')) := by
    rintro ⟨j', hj'last, hj'not⟩
    have hj' : j = j' := Fin.ext (by omega)
    subst hj'
    rw [castLeaf_child j α a hlast, castLeaf_child_prefix j α a hlast] at hj'not
    exact hj'not hmem
  unfold polyTerminalCoefficient ordinaryCoefficientRewrite ordinaryVanishOn
  dsimp only
  exact ite_eq_right hnot

/-- Extending a prefix `α : Space j.val` by `c : ℝ` via `Fin.snoc α c` is a
reachable raw prefix of `T` if and only if `α` is a reachable raw prefix of `T`
and `c ∈ T.children sign j α`. -/
theorem reachableRawPrefix_snoc_iff (T : PacketTree m n b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (c : ℝ) (hd : j.val + 1 ≤ m) :
    reachableRawPrefix T sign hd (Fin.snoc α c) ↔
      reachableRawPrefix T sign (Nat.le_of_lt j.isLt) α ∧ c ∈ T.children sign j α := by
  constructor
  · intro h
    have hinit := reachableRawPrefix_init T sign h
    have hlast := reachableRawPrefix_last T sign h
    rw [Fin.init_snoc, Fin.snoc_last] at hlast
    rw [Fin.init_snoc] at hinit
    exact ⟨hinit, hlast⟩
  · rintro ⟨hα, hc⟩ i
    refine Fin.lastCases ?_ ?_ i
    · change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) ∈
        T.children sign j (Fin.init (Fin.snoc α c : Space (j.val + 1)))
      simpa only [Fin.snoc_last, Fin.init_snoc] using hc
    · intro i₀
      change (Fin.snoc α c : Space (j.val + 1)) i₀.castSucc ∈
        T.children sign ⟨i₀.val, lt_of_lt_of_le i₀.castSucc.isLt hd⟩
          (fun l : Fin i₀.val => Fin.init (Fin.snoc α c : Space (j.val + 1)) ⟨l.val, lt_trans l.isLt i₀.isLt⟩)
      simpa only [Fin.snoc_castSucc, Fin.init_snoc] using hα i₀

/-- A pair of extended prefixes `(Fin.snoc p_f c_f, Fin.snoc p_g c_g)` belongs to
`rawPrefixProductFiber T U sign hd (Fin.snoc α c)` if and only if `(p_f, p_g)`
belongs to `rawPrefixProductFiber T U sign (Nat.le_of_lt j.isLt) α`,
`c_f ∈ T.children sign j p_f`, `c_g ∈ U.children sign j p_g`, and `c_f + c_g = c`. -/
theorem rawPrefixProductFiber_snoc_iff (T U : PacketTree m n b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (c : ℝ) (hd : j.val + 1 ≤ m)
    (p_f p_g : Space j.val) (c_f c_g : ℝ) :
    (Fin.snoc p_f c_f, Fin.snoc p_g c_g) ∈ rawPrefixProductFiber T U sign hd (Fin.snoc α c) ↔
      (p_f, p_g) ∈ rawPrefixProductFiber T U sign (Nat.le_of_lt j.isLt) α ∧
      c_f ∈ T.children sign j p_f ∧ c_g ∈ U.children sign j p_g ∧ c_f + c_g = c := by
  constructor
  · rintro ⟨hf, hg, hsum⟩
    obtain ⟨hf', hcf⟩ := (reachableRawPrefix_snoc_iff T sign j p_f c_f hd).mp hf
    obtain ⟨hg', hcg⟩ := (reachableRawPrefix_snoc_iff U sign j p_g c_g hd).mp hg
    have hsum_α : p_f + p_g = α := by
      funext i
      have hi := congrFun hsum i.castSucc
      simpa only [Pi.add_apply, Fin.snoc_castSucc] using hi
    have hsum_c : c_f + c_g = c := by
      have hl := congrFun hsum (Fin.last j.val)
      simpa only [Pi.add_apply, Fin.snoc_last] using hl
    exact ⟨⟨hf', hg', hsum_α⟩, hcf, hcg, hsum_c⟩
  · rintro ⟨⟨hf, hg, hsum_α⟩, hcf, hcg, hsum_c⟩
    refine ⟨(reachableRawPrefix_snoc_iff T sign j p_f c_f hd).mpr ⟨hf, hcf⟩,
      (reachableRawPrefix_snoc_iff U sign j p_g c_g hd).mpr ⟨hg, hcg⟩, ?_⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Pi.add_apply, Fin.snoc_last, hsum_c]
    · intro i₀
      have hi := congrFun hsum_α i₀
      simpa only [Pi.add_apply, Fin.snoc_castSucc] using hi

end Hilbert16.PacketCalculus
