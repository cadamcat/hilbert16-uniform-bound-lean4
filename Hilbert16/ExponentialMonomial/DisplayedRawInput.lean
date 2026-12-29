import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.ExponentialMonomial.Pending.DisplayedNonrootCommonJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedCanonicalRawSources
import Hilbert16.ExponentialMonomial.Pending.DisplayedRequestedRawSources
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
/-!
# Exponential monomial packet assembly

The displayed first-band monomial, with its later-rate unit corrections,
assembles into the raw exponential monomial packet: the core, regime, plan,
coherence and ordinary room are the displayed ones, while path availability,
estimates, independent tests and compatible extension are recorded as the
remaining analytic obligations.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The later-rate coefficient uses the exponential of the constant-term
background at that rate. Source: `04-calculus.tex:325–346`. -/
def MonomialScaleFormula (C : PacketCore Tag F n b)
    (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i)) : Prop :=
  ∀ sign j i,
    (rep sign j i).domain = ((C.backgroundAtlas i.val).coefficient sign (0 : Space m)).domain ∧
    ∀ z, (rep sign j i).value z = Complex.exp (((C.backgroundAtlas i.val).coefficient sign (0 : Space m)).value z)

/-- Later-rate scale germs with ordinary representatives for the displayed
monomial correction product. At each later node this is the exponential of
the constant-term background coefficient from the packet background atlas:
the background factor `e ^ bᵢ` in the dependent-power identity, while the
varying background part rides in the rate-difference bracket.
Source: 04-calculus.tex:325–346. -/
theorem monomialScaleData_with_formula (C : PacketCore Tag F n b) (_γ : Space m) :
    ∃ (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b),
      ∃ (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)),
        MonomialScaleFormula C scaleCoeff scaleRep := by
  let rep (sign : Bool) (i : Fin m) := (C.backgroundAtlas i).coefficient sign (0 : Space m)
  have hV : ∀ (sign : Bool) (i : Fin m), AnalyticOnNhd ℂ
      (fun z : ComplexSpace n => Complex.exp ((rep sign i).value z))
      (rep sign i).domain := by
    intro sign i z hz
    exact analyticAt_cexp.comp ((rep sign i).analytic z hz)
  have hcoe : AnalyticAt ℝ (fun t : Space n => (fun j => ((t j : ℝ) : ℂ))) b :=
    AnalyticAt.pi fun j =>
      (Complex.ofRealCLM.analyticAt _).comp
        ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt _)
  have hAt : ∀ (sign : Bool) (i : Fin m), AnalyticAt ℝ
      (fun t : Space n => Complex.exp ((rep sign i).value (fun j => ((t j : ℝ) : ℂ)))) b := by
    intro sign i
    have houter : AnalyticAt ℝ
        (fun z : ComplexSpace n => Complex.exp ((rep sign i).value z))
        (fun j => ((b j : ℝ) : ℂ)) :=
      ((hV sign i) _ ((rep sign i).contains_germ)).restrictScalars
    show AnalyticAt ℝ ((fun z : ComplexSpace n => Complex.exp ((rep sign i).value z)) ∘
      (fun t : Space n => (fun j => ((t j : ℝ) : ℂ)))) b
    exact houter.comp hcoe
  refine ⟨fun sign _ i => ComplexOrdinaryGerm.ofFun
      (fun t : Space n => Complex.exp ((rep sign i.val).value (fun j => ((t j : ℝ) : ℂ))))
      (hAt sign i.val),
    fun sign _ i =>
      { domain := (rep sign i.val).domain,
        domain_open := (rep sign i.val).domain_open,
        contains_germ := (rep sign i.val).contains_germ,
        value := fun z => Complex.exp ((rep sign i.val).value z),
        analytic := hV sign i.val,
        coefficient_germ := rfl },
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

/-- The later-rate exponential coefficients have ordinary representatives. -/
theorem monomialScaleData (C : PacketCore Tag F n b) (_γ : Space m) :
    ∃ (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b),
      ∃ (_ : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)),
        True := by
  obtain ⟨coeff, rep, _⟩ := monomialScaleData_with_formula C _γ
  exact ⟨coeff, rep, trivial⟩

/-- Map a packet atom of `displayedCore` to the corresponding atom of `C`. -/
def displayedToBaseAtom (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PacketAtom (displayedCore F C γ scaleCoeff scaleRep) → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

/-- Predicate for packet atoms that do not reference `.raw`. -/
def IsNonRawAtom {C' : PacketCore Tag F n b} : PacketAtom C' → Prop
  | .raw _ _ => False
  | .backgroundRaw _ _ _ => True
  | .background _ _ _ => True
  | .logarithm _ _ _ => True
  | .cutoff _ => True

/-- Map a packet formula of `displayedCore` to the corresponding formula of `C`. -/
def displayedToBaseFormula (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PacketFormula (displayedCore F C γ scaleCoeff scaleRep) → PacketFormula C
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (displayedToBaseAtom F C γ scaleCoeff scaleRep a)
  | .add f g => .add (displayedToBaseFormula F C γ scaleCoeff scaleRep f)
      (displayedToBaseFormula F C γ scaleCoeff scaleRep g)
  | .mul f g => .mul (displayedToBaseFormula F C γ scaleCoeff scaleRep f)
      (displayedToBaseFormula F C γ scaleCoeff scaleRep g)
  | .inv f => .inv (displayedToBaseFormula F C γ scaleCoeff scaleRep f)
  | .exp f => .exp (displayedToBaseFormula F C γ scaleCoeff scaleRep f)
  | .differentiate s f =>
      .differentiate s (displayedToBaseFormula F C γ scaleCoeff scaleRep f)

/-- Predicate for packet formulas whose atoms are all non-raw. -/
def IsNonRawFormula {C' : PacketCore Tag F n b} : PacketFormula C' → Prop
  | .constant _ => True
  | .coordinate _ => True
  | .atom a => IsNonRawAtom a
  | .add f g => IsNonRawFormula f ∧ IsNonRawFormula g
  | .mul f g => IsNonRawFormula f ∧ IsNonRawFormula g
  | .inv f => IsNonRawFormula f
  | .exp f => IsNonRawFormula f
  | .differentiate _ f => IsNonRawFormula f

theorem isNonRawAtom_of_mem_atoms {C' : PacketCore Tag F n b}
    {f : PacketFormula C'} (hf : IsNonRawFormula f) :
    ∀ a ∈ f.atoms, IsNonRawAtom a := by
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

theorem displayedToBaseAtom_mem_atoms (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (f : PacketFormula (displayedCore F C γ scaleCoeff scaleRep))
    {a : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)} (ha : a ∈ f.atoms) :
    displayedToBaseAtom F C γ scaleCoeff scaleRep a ∈
      (displayedToBaseFormula F C γ scaleCoeff scaleRep f).atoms := by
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

theorem displayedToBaseFormula_eval (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (f : PacketFormula (displayedCore F C γ scaleCoeff scaleRep))
    (v_base : PacketAtom C → ComplexSpace (n + k) → ℂ) :
    f.eval (fun a => v_base (displayedToBaseAtom F C γ scaleCoeff scaleRep a)) =
      (displayedToBaseFormula F C γ scaleCoeff scaleRep f).eval v_base := by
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
  | differentiate s f ih =>
    funext x
    change complexIndependentJet [s] (f.eval _) x =
      complexIndependentJet [s] ((displayedToBaseFormula F C γ scaleCoeff scaleRep f).eval v_base) x
    rw [ih]

theorem displayedToBaseFormula_regularAt (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (f : PacketFormula (displayedCore F C γ scaleCoeff scaleRep))
    (v_base : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (displayedToBaseFormula F C γ scaleCoeff scaleRep f).RegularAt v_base x →
      f.RegularAt (fun a => v_base (displayedToBaseAtom F C γ scaleCoeff scaleRep a)) x := by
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
    rwa [displayedToBaseFormula_eval]
  | exp _ ih => exact ih
  | differentiate _ _ ih => exact ih

/-- Transport a `FormulaEvaluation` of a non-raw formula from `E_base` to
`displayedEvaluationOfBase`, preserving `.jet` definitionally. -/
def displayedFormulaEvaluationOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E_base : PacketEvaluation C T)
    {f : PacketFormula (displayedCore F C γ scaleCoeff scaleRep)}
    {f_base : PacketFormula C}
    (hf : IsNonRawFormula f)
    (heq : displayedToBaseFormula F C γ scaleCoeff scaleRep f = f_base)
    {S : Set ℂ}
    (F_base : FormulaEvaluation E_base f_base S) :
    FormulaEvaluation
      (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E_base) f S where
  atom_domains a ha := by
    subst heq
    have hnoraw := isNonRawAtom_of_mem_atoms hf a ha
    have hmem := displayedToBaseAtom_mem_atoms F C γ scaleCoeff scaleRep f ha
    cases a with
    | raw _ _ => exact False.elim hnoraw
    | backgroundRaw l sign α => exact F_base.atom_domains (.backgroundRaw l sign α) hmem
    | background sign j l =>
      exact fun _ hz => T.mem_weaken_domain_of_backstep
        (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl
        (F_base.atom_domains (.background sign j l) hmem hz)
    | logarithm sign j l =>
      exact fun _ hz => T.mem_weaken_domain_of_backstep
        (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl
        (F_base.atom_domains (.logarithm sign j l) hmem hz)
    | cutoff c => exact F_base.atom_domains (.cutoff c) hmem
  jet := F_base.jet
  local_formula z hz := by
    subst heq
    obtain ⟨W, v_base, hWopen, hzW, hrep, hreg, hjet⟩ := F_base.local_formula z hz
    refine ⟨W, fun a => v_base (displayedToBaseAtom F C γ scaleCoeff scaleRep a),
      hWopen, hzW, ?_, ?_, ?_⟩
    · intro a ha
      have hnoraw := isNonRawAtom_of_mem_atoms hf a ha
      have hmem := displayedToBaseAtom_mem_atoms F C γ scaleCoeff scaleRep f ha
      cases a with
      | raw _ _ => exact False.elim hnoraw
      | backgroundRaw l sign α => exact hrep (.backgroundRaw l sign α) hmem
      | background sign j l => exact hrep (.background sign j l) hmem
      | logarithm sign j l => exact hrep (.logarithm sign j l) hmem
      | cutoff c => exact hrep (.cutoff c) hmem
    · intro x hx
      exact displayedToBaseFormula_regularAt F C γ scaleCoeff scaleRep f v_base x (hreg x hx)
    · intro word
      rw [displayedToBaseFormula_eval]
      exact hjet word

theorem displayedToBaseFormula_sum (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (fs : List (PacketFormula (displayedCore F C γ scaleCoeff scaleRep))) :
    displayedToBaseFormula F C γ scaleCoeff scaleRep (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map (displayedToBaseFormula F C γ scaleCoeff scaleRep)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (displayedToBaseFormula F C γ scaleCoeff scaleRep f).add
      (displayedToBaseFormula F C γ scaleCoeff scaleRep (PacketFormula.sum fs)) =
      (displayedToBaseFormula F C γ scaleCoeff scaleRep f).add
      (PacketFormula.sum (fs.map (displayedToBaseFormula F C γ scaleCoeff scaleRep)))
    rw [ih]

theorem displayedToBaseFormula_backgroundTransition (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    displayedToBaseFormula F C γ scaleCoeff scaleRep
      (PacketFormula.backgroundTransition l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
    displayedToBaseFormula, displayedToBaseAtom, displayedToBaseFormula_sum, List.map_map]
  rfl

theorem isNonRawFormula_sum {C' : PacketCore Tag F n b}
    (fs : List (PacketFormula C')) (hfs : ∀ f ∈ fs, IsNonRawFormula f) :
    IsNonRawFormula (PacketFormula.sum fs) := by
  induction fs with
  | nil => exact trivial
  | cons f fs ih =>
    exact ⟨hfs f List.mem_cons_self, ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))⟩

theorem isNonRawFormula_backgroundTransition (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    IsNonRawFormula
      (PacketFormula.backgroundTransition
        (C := displayedCore F C γ scaleCoeff scaleRep) l sign j terms) := by
  refine ⟨trivial, trivial, ?_⟩
  apply isNonRawFormula_sum
  intro f hf
  rcases List.mem_map.mp hf with ⟨a, _, rfl⟩
  exact ⟨⟨trivial, trivial⟩, trivial⟩

theorem displayedToBaseFormula_backgroundLabelTransition (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    displayedToBaseFormula F C γ scaleCoeff scaleRep
      (PacketFormula.backgroundLabelTransition l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms := by
  simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
    displayedToBaseFormula, displayedToBaseAtom, displayedToBaseFormula_sum, List.map_map]
  rfl

theorem isNonRawFormula_backgroundLabelTransition (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    IsNonRawFormula
      (PacketFormula.backgroundLabelTransition
        (C := displayedCore F C γ scaleCoeff scaleRep) l sign j α terms) := by
  refine ⟨trivial, trivial, ?_⟩
  apply isNonRawFormula_sum
  intro f hf
  rcases List.mem_map.mp hf with ⟨a, _, rfl⟩
  exact ⟨⟨trivial, trivial⟩, trivial⟩

/-- Raw-side threshold combining `scaleThreshold m N_buf` and `rawThreshold`. -/
def displayedRawScaleThreshold (m : ℕ) (N_buf : ℕ)
    (rawThreshold : RateThreshold m) : RateThreshold m :=
  ⟨(scaleThreshold m N_buf).comparisons ++ rawThreshold.comparisons⟩

/-- Merged threshold combining `B_base.threshold`, `scaleThreshold m N_buf`, and `rawThreshold`. -/
def displayedMergedThreshold
    {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ) (rawThreshold : RateThreshold m) : RateThreshold m :=
  ⟨B_base.threshold.comparisons ++ (displayedRawScaleThreshold m N_buf rawThreshold).comparisons⟩

theorem displayedMergedThreshold_ready_base
    {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ) (rawThreshold : RateThreshold m)
    {P : FreePath F} {u : ℝ}
    (hr : (displayedMergedThreshold B_base N_buf rawThreshold).Ready P u) :
    B_base.threshold.Ready P u :=
  fun e he => hr e (List.mem_append_left _ he)

theorem displayedMergedThreshold_ready_raw
    {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A_base : ControlledPacketTests F b Q ι}
    {E_base : ∀ i, PacketEvaluation C (A_base.test i)}
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ) (rawThreshold : RateThreshold m)
    {P : FreePath F} {u : ℝ}
    (hr : (displayedMergedThreshold B_base N_buf rawThreshold).Ready P u) :
    rawThreshold.Ready P u :=
  fun e he => hr e (List.mem_append_right _ (List.mem_append_right _ he))

/-- Transport `UniformBackgroundTransition` from `B_base` to `displayedEvaluationOfBase`. -/
def displayedBackgroundTransitionOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H_thresh : RateThreshold m)
    {C0 : ℝ} (hC0 : B_base.constant ≤ C0)
    (hReady : ∀ (i : ι) (z : ℂ),
      H_thresh.Ready (A_base.test i).path z.re →
        B_base.threshold.Ready (A_base.test i).path z.re)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).transitions)
    (hmt : t.Matches sign j 0) :
    UniformBackgroundTransition
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      l sign j t.budget H_thresh C0 :=
  let hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  let T_bg := B_base.background_transition l sign j t (hWQ.2.2.2.2.2.2.1 t ht) hmt
  { truncation := T_bg.truncation
    truncation_terms := T_bg.truncation_terms
    cutoff_positive := T_bg.cutoff_positive
    evaluation := fun i =>
      displayedFormulaEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)
        (isNonRawFormula_backgroundTransition F C γ scaleCoeff scaleRep l sign j
          T_bg.truncation.terms.toList)
        (displayedToBaseFormula_backgroundTransition F C γ scaleCoeff scaleRep
          l sign j T_bg.truncation.terms.toList)
        ((T_bg.evaluation i).restrict (fun z hz =>
          ⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .fringe hz.1,
            hz.2.1, hReady i z hz.2.2⟩))
    estimate := fun i word hw z hz =>
      (T_bg.estimate i word (hWQ.2.2.1 hw) z
        ⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .fringe hz.1,
          hz.2.1, hReady i z hz.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hC0 (Real.exp_nonneg _))
    zero_child := fun i h word hw z hz =>
      T_bg.zero_child i h word (hWQ.2.2.1 hw) z
        ⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .fringe hz.1,
          hz.2.1, hReady i z hz.2.2⟩ }

/-- Base background-label transitions are displayed background-label transitions. -/
def displayedBackgroundLabelTransitionOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H_thresh : RateThreshold m)
    {C0 : ℝ} (hC0 : B_base.constant ≤ C0)
    (hReady : ∀ (i : ι) (z : ℂ),
      H_thresh.Ready (A_base.test i).path z.re →
        B_base.threshold.Ready (A_base.test i).path z.re)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (t : TransitionRequest m)
    (ht : t ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).transitions)
    (hα : α ≠ 0)
    (hreq : RequestedBackgroundTransition (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
      l sign j α t) :
    UniformBackgroundLabelTransition
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      l sign j α t.budget H_thresh C0 :=
  let hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  let T_bg := B_base.background_label_transition l sign j α t (hWQ.2.2.2.2.2.2.1 t ht) hα
    (by
      obtain ⟨hmt, u, hu, hs, hb, hl⟩ := hreq
      exact ⟨hmt, u, hWQ.2.2.2.1 u hu, hs, hb, hl⟩)
  { truncation := T_bg.truncation
    truncation_terms := T_bg.truncation_terms
    evaluation := fun i =>
      displayedFormulaEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)
        (isNonRawFormula_backgroundLabelTransition F C γ scaleCoeff scaleRep l sign j α
          T_bg.truncation.terms.toList)
        (displayedToBaseFormula_backgroundLabelTransition F C γ scaleCoeff scaleRep
          l sign j α T_bg.truncation.terms.toList)
        ((T_bg.evaluation i).restrict (fun z hz =>
          ⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .fringe hz.1,
            hz.2.1, hReady i z hz.2.2⟩))
    estimate := fun i word hw z hz =>
      (T_bg.estimate i word (hWQ.2.2.1 hw) z
        ⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .fringe hz.1,
          hz.2.1, hReady i z hz.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hC0 (Real.exp_nonneg _)) }

/-- Base-evaluation formula for the child sum of a terminal off-path transition
(`hm : t.band.val + 1 = m`, `¬ labelAgrees γ ⟨t.band.castSucc, t.prefixValues⟩`),
expressed purely in terms of `transitionWeightJet E_base` and the ordinary leaf
coefficient `displayedCoeff`. -/
def baseTerminalOffPathTransitionSumJet
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R' : PacketRequest m n k b} {T_base : PacketTest F n b R'}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hm : t.band.val + 1 = m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ∑ c ∈ terms,
    ((wordSplits word).map fun qp =>
      transitionWeightJet E_base t.sign t.band c qp.1 z *
        complexIndependentJet qp.2
          (fun y => (displayedCoeff F C γ scaleCoeff scaleRep t.sign
            (castLeaf (PacketLabel.child t.band t.prefixValues c) hm)).value
            (ordinaryProjection y))
          (T_base.input z)).sum

@[simp] theorem baseTerminalOffPathTransitionSumJet_empty
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R' : PacketRequest m n k b} {T_base : PacketTest F n b R'}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hm : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    baseTerminalOffPathTransitionSumJet F C γ scaleCoeff scaleRep E_base t hm ∅ word z = 0 :=
  Finset.sum_empty

/-- Minimal raw-side input for `displayedDifferentiatedBoundsOfBase`.
All background-side fields (`background_raw_growth`, `background_raw_side`,
`safe_columns`, `joinPrecision`, `fringePrecision`, `background_join`,
`background_fringe`, `background_transition`, `differentiated_background_join`),
threshold merging, `scale_ge` (via `scale_ge_of_scaleThreshold`), and constant
selection (`B_base.constant ≤ C0`, `C_raw ≤ C0`, `C_tr ≤ C0`) are
proved from `B_base : DifferentiatedPacketBounds A_base E_base` and
`hbuf : ∀ i, (A_base.test i).geometry.bufferPower ≤ N_buf`.
All raw growth bounds (`raw_growth`, `side_growth`, and `safe_columns`'s
`raw_growth`/`raw_entering`) are proved from `raw_growth`, `raw_side_growth` and
`raw_column_growth`; every transition
estimate is `transition_bound`.
Background and background-raw source decompositions are the base ones
(`displayedOutputSources`); raw source decompositions, their uniform constants
their loss conditions and their base sources are the fields `rawSources`,
`rawSource_*`; the displayed raws are loss-controlled where the base is
(`raw_loss`). -/
structure DisplayedBaseRawInput (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (_h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) where
  rawThreshold : RateThreshold m
  rawThreshold_expressions : ∀ e ∈ rawThreshold.comparisons,
    ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1
  C_raw : ℝ
  /-- Raw growth of every requested displayed raw, on-path tails and off-path
  Taylor raws alike, after any requested independent derivatives, on the band
  room with the entering term (04-calculus.tex:101–109,288–306). -/
  raw_growth :
    ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room sign j).belowSide →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign ⟨j.castSucc, α⟩ z →
      (A_base.test i).InWindow B_base.threshold z.re →
      rawThreshold.Ready (A_base.test i).path z.re →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep _h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        C_raw * (((A_base.test i).geometry.determination sign j).scale j z).re +
          C_raw * (A_base.test i).path.enteringExceptional j
  /-- The improvement on the band's own fringe, without the entering term. -/
  raw_side_growth :
    ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room sign j).fringe →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign ⟨j.castSucc, α⟩ z →
      (A_base.test i).InWindow B_base.threshold z.re →
      rawThreshold.Ready (A_base.test i).path z.re →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep _h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        C_raw * (((A_base.test i).geometry.determination sign j).scale j z).re
  /-- Every safe column of the base is a safe column of the displayed raws. -/
  raw_column_growth :
    ∀ (i : ι) (u : ℝ), SafeColumn (E_base i) B_base.threshold B_base.constant u →
      (∀ sign (j : Fin m) (α : Space j.val),
        ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
        z ∈ ((A_base.test i).geometry.room sign j).belowSide → z.re = u →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign ⟨j.castSucc, α⟩ z →
        (A_base.test i).InWindow B_base.threshold z.re →
        rawThreshold.Ready (A_base.test i).path z.re →
        logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep _h_src (E_base i)).raw
          sign ⟨j.castSucc, α⟩).jet word z) ≤
          C_raw * (((A_base.test i).geometry.determination sign j).scale j z).re) ∧
      (∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val),
        (A_base.test i).path.scale j u /
            Real.rpow ((A_base.test i).path.referenceLog j u)
              ((A_base.test i).geometry.sidePower + 3) <
          (A_base.test i).path.enteringExceptional j →
        ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
        z ∈ ((A_base.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((A_base.test i).geometry.room sign j).domain →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign ⟨j.castSucc, α⟩ z →
        (A_base.test i).InWindow B_base.threshold z.re →
        rawThreshold.Ready (A_base.test i).path z.re →
        |(A_base.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (A_base.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
            (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).collarWindowConstant *
              Real.log (2 + (A_base.test i).path.enteringExceptional j) →
        logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep _h_src (E_base i)).raw
          sign ⟨j.castSucc, α⟩).jet word z) ≤
          C_raw * (((A_base.test i).geometry.determination sign j).scale j z).re)
  C_tr : ℝ
  /-- The differentiated transition remainder of every requested transition, at
  the plan truncation: the Taylor remainder of the band expansion
  (04-calculus.tex:288–354). -/
  transition_bound :
    ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions) (i : ι)
      (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
      (A_base.test i).InWindow B_base.threshold z.re →
      rawThreshold.Ready (A_base.test i).path z.re →
      ‖transitionRemainderJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep _h_src (E_base i))
        t (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) t.sign t.band t.prefixValues
          t.budget).terms
        word z‖ ≤
        C_tr * Real.exp (-t.budget *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)
  /-- Raw defects are finite sums of supported sources. On the first band this
  is the empty sum; on later bands the band monomial's defects pull back the
  base background defects through the actual chain rule (04-calculus.tex:407–452). -/
  rawSources : ∀ (i : ι) (sign : Bool) (j : Fin m) (s : Bool) (α : PacketLabel m),
    RequestedSourceObject (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j
      (PacketAtom.raw s α : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)) →
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
    ∀ direction : DefectDirection (n + k),
    SourceDecomposition (displayedEvaluationOfBase F C γ scaleCoeff scaleRep _h_src (E_base i))
      sign j (PacketAtom.raw s α) word direction rawThreshold
  rawSourceCount : ℕ
  rawSource_count : ∀ i sign j s α ha word hw direction,
    (rawSources i sign j s α ha word hw direction).count ≤ rawSourceCount
  rawSourcePrecision : ℝ
  rawSourcePrecision_positive : 0 < rawSourcePrecision
  rawSource_precision : ∀ i sign j s α ha word hw direction q,
    rawSourcePrecision ≤ ((rawSources i sign j s α ha word hw direction).source q).precision
  rawSource_cost_lower : ∀ i sign j s α ha word hw direction q,
    rawSourcePrecision ≤ ((rawSources i sign j s α ha word hw direction).source q).costLower
  rawSource_prefactor : ∀ i sign j s α ha word hw direction q,
    ((rawSources i sign j s α ha word hw direction).source q).prefactor ≤ C_raw
  /-- The displayed raws are loss-controlled wherever the base factors are, at
  `κ X + κ'` (04-calculus.tex:305–310,407–415). -/
  lossFactor : ℝ
  lossShift : ℝ
  raw_loss : DisplayedRawLoss F C γ scaleCoeff scaleRep _h_src A_base E_base B_base
    lossFactor lossShift
  /-- The later-band factors stay bounded wherever the base ones are `o(V_j)`
  (03-separation.tex:197–202; 04-calculus.tex:425–429). -/
  raw_join_loss : DisplayedRawJoinLoss F C γ scaleCoeff scaleRep _h_src A_base E_base B_base
    lossFactor lossShift
  /-- The join reserve of the displayed bounds, at least the base reserve. -/
  joinReserve : ℝ
  joinReserve_base : B_base.joinReserve ≤ joinReserve
  joinReserve_lt_one : joinReserve < 1
  /-- Each raw source term retains every differentiated loss condition, with
  the base join weight (03-separation.tex:187–204; 04-calculus.tex:407–452). -/
  rawSource_losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ cut : RateThreshold m,
    NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut →
    ∀ i sign j s α ha word hw direction q,
      DisplayedTermLosses F C γ scaleCoeff scaleRep _h_src A_base E_base i (.raw s α)
        ((rawSources i sign j s α ha word hw direction).source q)
        (lossFactor * eta) (lossFactor * c + lossShift) B_base.joinWeight joinReserve cut
  /-- Every raw cutoff source lies in a base cutoff source of the same member,
  sign and band, with the same cost (04-calculus.tex:305–310,407–452). -/
  rawSource_base : ∀ i sign j s α ha word hw direction q,
    ((rawSources i sign j s α ha word hw direction).source q).mechanism.joinIndex = none →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = none ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        rawThreshold.Ready (A_base.test i).path z.re →
        ((rawSources i sign j s α ha word hw direction).source q).value z ≠ 0 →
        z ∈ s_b.active ∧
          ((rawSources i sign j s α ha word hw direction).source q).cost z = s_b.term.cost z
  /-- Every raw join source lies in a base join source of the same member, sign,
  band and join index, and keeps the reserved part of its join precision
  (03-separation.tex:192–200; 04-calculus.tex:416–424). -/
  rawSource_join_base : ∀ i sign j s α ha word hw direction q (j' : Fin m),
    ((rawSources i sign j s α ha word hw direction).source q).mechanism.joinIndex = some j' →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = some j' ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      B_base.joinReserve * (s_b.term.precision * s_b.term.costLower) ≤
        joinReserve * (((rawSources i sign j s α ha word hw direction).source q).precision *
          ((rawSources i sign j s α ha word hw direction).source q).costLower) ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        rawThreshold.Ready (A_base.test i).path z.re →
        ((rawSources i sign j s α ha word hw direction).source q).value z ≠ 0 → z ∈ s_b.active

/-- A safe column pays for each Taylor factor on its actual base occurrence,
including the entering window in the preceding collar.
Source: 03-separation.tex:91–172 and 04-calculus.tex:95–109,288–354. -/
theorem displayedSafeColumnOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ)
    (H : DisplayedBaseRawInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base)
    (i : ι) (u : ℝ) (hcol_base : SafeColumn (E_base i) B_base.threshold B_base.constant u) :
    SafeColumn (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      (displayedMergedThreshold B_base N_buf H.rawThreshold)
      (max (max B_base.constant H.C_raw) H.C_tr) u := by
  let hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  let A := A_base.weaken hWQ rfl
  let C0 : ℝ := max (max B_base.constant H.C_raw) H.C_tr
  have hbase_le : B_base.constant ≤ C0 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hraw_le : H.C_raw ≤ C0 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hreq_bg : ∀ sign j α l,
      RequestedBackgroundLabel (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j α l →
        RequestedBackgroundLabel Q sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hb, hl⟩
    exact ⟨u, hWQ.2.2.2.1 u hu, hs, hb, hl⟩
  have pull {sign : Bool} {l : Fin m} {α : PacketLabel m} {z : ℂ}
      (h : (A.test i).BackgroundDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
        l sign α z) : (A_base.test i).BackgroundDemandAt Q l sign α z := by
    obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := h
    exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
      (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz⟩
  obtain ⟨hcolg, hcole⟩ := H.raw_column_growth i u hcol_base
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j α word hw z hz hzu hr use
    have main := PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) use
    exact (hcolg sign j α word hw z
      ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz) hzu main
      ⟨hr.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr.2⟩
      (displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hr.2)).trans
      (mul_le_mul_of_nonneg_right hraw_le ((A.test i).geometry.scale_re_positive le_rfl hz.1).le)
  · intro sign j hj α hineq word hw z hzc hzdom hr use hwin
    have main := PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) use
    exact (hcole sign j hj α hineq word hw z
      ((A_base.test i).weaken_collar_subset hWQ hzc)
      ((A_base.test i).weaken_domain_subset hWQ hzdom) main
      ⟨hr.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr.2⟩
      (displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hr.2) hwin).trans
      (mul_le_mul_of_nonneg_right hraw_le ((A.test i).geometry.scale_re_positive le_rfl hzdom).le)
  · intro sign j α l hreq word hw z hz hzu hr use
    have h1 := hcol_base.background_growth sign j α l (hreq_bg sign j α l hreq)
      word (hWQ.2.2.1 hw) z
      ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz) hzu
      ⟨hr.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr.2⟩ (pull use)
    exact h1.trans (mul_le_mul_of_nonneg_right hbase_le
      ((A.test i).geometry.scale_re_positive le_rfl hz.1).le)
  · intro sign j h α l hreq hineq word hw z hzcol hzdom hr use hwin
    have h1 := hcol_base.background_entering sign j h α l (hreq_bg sign j α l hreq)
      hineq word (hWQ.2.2.1 hw) z
      ((A_base.test i).weaken_collar_subset hWQ hzcol)
      ((A_base.test i).weaken_domain_subset hWQ hzdom)
      ⟨hr.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr.2⟩ (pull use) hwin
    exact h1.trans (mul_le_mul_of_nonneg_right hbase_le
      ((A.test i).geometry.scale_re_positive le_rfl hzdom).le)

/-- Uniform bounds and fixed supported source lists of the displayed
monomial, before assigning numerical losses. Every source value, cost,
prefactor and retained precision is fixed at this stage.
Source: 04-calculus.tex:315–354,407–452. -/
abbrev displayedUniformBoundsOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ)
    (H : DisplayedBaseRawInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base) :
    UniformPacketBounds
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) :=
  let hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  let A := A_base.weaken hWQ rfl
  have rooms (i : ι) (sign : Bool) (j : Fin m) :
      (A.test i).geometry.room sign j = (A_base.test i).geometry.room sign j :=
    (A_base.test i).weaken_room_of_backstep hWQ rfl sign j
  have starts (i : ι) : (A.test i).geometry.commonStart = (A_base.test i).geometry.commonStart :=
    (A_base.test i).weaken_commonStart_of_backstep hWQ rfl
  let E := fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)
  let T_merged := displayedMergedThreshold B_base N_buf H.rawThreshold
  let C0 : ℝ := max (max B_base.constant H.C_raw) H.C_tr
  have hbase_le : B_base.constant ≤ C0 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hraw_le : H.C_raw ≤ C0 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have htr_le : H.C_tr ≤ C0 := le_max_right _ _
  have hC0_pos : 0 < C0 := lt_of_lt_of_le B_base.constant_positive hbase_le
  have hC0_nn : 0 ≤ C0 := le_of_lt hC0_pos
  have hent : ∀ (i : ι) (j : Fin m), 0 ≤ (A.test i).path.enteringExceptional j :=
    fun i j => (A.test i).path.enteringExceptional_nonnegative j
  have hreq_bg : ∀ sign j α l,
      RequestedBackgroundLabel (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j α l →
        RequestedBackgroundLabel Q sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hb, hl⟩
    exact ⟨u, hWQ.2.2.2.1 u hu, hs, hb, hl⟩
  have pull {i : ι} {sign : Bool} {l : Fin m} {α : PacketLabel m} {z : ℂ}
      (h : (A.test i).BackgroundDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)
        l sign α z) : (A_base.test i).BackgroundDemandAt Q l sign α z := by
    obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := h
    exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
      (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz⟩
  have cov : ∀ i (z : ℂ), (A.test i).InWindow T_merged z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z :=
    fun i z hz => displayedEvaluationOfBase_coverAt F C γ scaleCoeff scaleRep h_src (E_base i)
      (B_base.coverage i z ⟨hz.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hz.2⟩)
  let U : UniformPacketBounds A E :=
    { constant := C0
      constant_positive := hC0_pos
      threshold := T_merged
      threshold_expressions := fun e he => by
        rcases List.mem_append.mp he with he | he
        · exact B_base.threshold_expressions e he
        · rcases List.mem_append.mp he with he | he
          · exact scaleThreshold_expressions A_base N_buf e he
          · exact H.rawThreshold_expressions e he
      coverage := cov
      comparisons_diverge := fun i e he => by
        rcases List.mem_append.mp he with he | he
        · exact B_base.comparisons_diverge i e he
        · rcases List.mem_append.mp he with he | he
          · exact scaleThreshold_comparisons_diverge A_base N_buf i e he
          · obtain ⟨t, ht, hteq⟩ := H.rawThreshold_expressions e he
            rw [hteq]
            exact A_base.comparisons_diverge i t ht
      raw_growth := fun i sign j α word hw z hz => by
        have main := PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) hz.2
        exact (H.raw_growth i sign j α word hw z
          ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1) main
          ⟨hz.1.2.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hz.1.2.2⟩
          (displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hz.1.2.2)).trans
          (add_le_add (mul_le_mul_of_nonneg_right hraw_le
            ((A.test i).geometry.scale_re_positive le_rfl hz.1.1.1).le)
            (mul_le_mul_of_nonneg_right hraw_le (hent i j)))
      side_growth := fun i sign j α word hw z hz use => by
        have main := PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) use
        exact (H.raw_side_growth i sign j α word hw z
          ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .fringe hz.1) main
          ⟨hz.2.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hz.2.2⟩
          (displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hz.2.2)).trans
          (mul_le_mul_of_nonneg_right hraw_le ((A.test i).geometry.scale_re_positive le_rfl hz.1.1).le)
      background_raw_growth := fun i sign j α l hreq word hw z hz hr use => by
        have h1 := B_base.background_raw_growth i sign j α l (hreq_bg sign j α l hreq)
          word (hWQ.2.2.1 hw) z
          ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz)
          ⟨hr.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr.2⟩ (pull use)
        have hscale_pos := (A.test i).geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz)
        have h2 : B_base.constant * (((A.test i).geometry.determination sign j).scale j z).re ≤
            C0 * (((A.test i).geometry.determination sign j).scale j z).re :=
          mul_le_mul_of_nonneg_right hbase_le (le_of_lt hscale_pos)
        have h3 : B_base.constant * (A.test i).path.enteringExceptional j ≤
            C0 * (A.test i).path.enteringExceptional j :=
          mul_le_mul_of_nonneg_right hbase_le
            ((A.test i).path.enteringExceptional_nonnegative j)
        exact h1.trans (add_le_add h2 h3)
      background_raw_side := fun i sign j α l hreq word hw z hz hr use => by
        have h1 := B_base.background_raw_side i sign j α l (hreq_bg sign j α l hreq)
          word (hWQ.2.2.1 hw) z
          ((A_base.test i).ownerRegion_weaken_subset hWQ sign j .fringe hz)
          ⟨hr.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr.2⟩ (pull use)
        have hscale_pos := (A.test i).geometry.scale_re_positive le_rfl hz.1
        exact h1.trans (mul_le_mul_of_nonneg_right hbase_le (le_of_lt hscale_pos))
      background_jets := by
        obtain ⟨Kb, hKb⟩ := B_base.background_jets
        exact ⟨Kb, fun i sign j l word hw z hz hr => hKb i sign j l word (hWQ.2.2.1 hw) z (by simp only [rooms] at hz; exact hz)
          (displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr)⟩
      safe_columns := fun i a ha hready => by
        obtain ⟨u, hu_mem, hcol_base⟩ := B_base.safe_columns i a (by rwa [starts] at ha)
          (fun u hu => displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold (hready u hu))
        exact ⟨u, hu_mem, displayedSafeColumnOfBase F C γ scaleCoeff scaleRep h_src ι
          A_base E_base B_base N_buf H i u hcol_base⟩
      transition := fun t ht =>
        let T_tr := sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) t.sign t.band
          t.prefixValues t.budget
        { truncation := T_tr
          truncation_terms := fun a ha => (T_tr.exact_terms a).mp ha |>.2
          evaluation := fun i =>
            transitionFormulaEvaluationOn (E i) t T_tr.terms (fun _ hz => hz.1)
              (fun z hz => (cov i z hz.2).1 _ _ (Or.inl ⟨t.band, t.prefixValues, rfl,
                parent_mem_outputLabels F C γ scaleCoeff R ht,
                BandRoom.fringe_subset_belowSide _ hz.1⟩))
              (fun c hc z hz => (cov i z hz.2).1 _ _ (Or.inr ⟨_,
                mem_sourceUses_of_base F C γ scaleCoeff scaleRep R
                  (child_mem_baseUses F C γ scaleCoeff R ht hc),
                rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz.1⟩))
          estimate := fun i word hw z hz => by
            change ‖transitionRemainderJet (E i) t T_tr.terms word z‖ ≤ _
            exact (H.transition_bound t ht i word hw z ((A_base.test i).weaken_fringe_subset hWQ hz.1)
              ⟨hz.2.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hz.2.2⟩
              (displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hz.2.2)).trans
              (mul_le_mul_of_nonneg_right htr_le (Real.exp_nonneg _)) }
      joinPrecision := B_base.joinPrecision
      joinPrecision_positive := B_base.joinPrecision_positive
      fringePrecision := B_base.fringePrecision
      fringePrecision_positive := B_base.fringePrecision_positive
      background_join := fun i sign j h l z hz hr =>
        (B_base.background_join i sign j h l z (by simp only [rooms] at hz; exact hz)
          (displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr)).trans
          (mul_le_mul_of_nonneg_right hbase_le (Real.exp_nonneg _))
      background_fringe := fun i sign j h l z hz hr =>
        (B_base.background_fringe i sign j h l z (by simp only [rooms] at hz; exact hz)
          (displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr)).trans
          (mul_le_mul_of_nonneg_right hbase_le (Real.exp_nonneg _))
      sourceCount := max B_base.sourceCount H.rawSourceCount
      sourcePrecision := min B_base.sourcePrecision H.rawSourcePrecision
      sourcePrecision_positive :=
        lt_min B_base.sourcePrecision_positive H.rawSourcePrecision_positive
      sources := fun i sign j a ha word hw direction =>
        displayedOutputSources F C γ scaleCoeff scaleRep h_src A_base E_base B_base
          H.rawThreshold H.rawSources T_merged
          (fun _ _ hr => displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr)
          (fun _ _ hr => displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hr)
          i sign j a ha word hw direction
      source_count := fun i sign j a ha word hw direction => by
        cases a with
        | raw s α =>
          exact (H.rawSource_count i sign j s α ha word hw direction).trans (le_max_right _ _)
        | background s j' l =>
          exact (B_base.source_count i sign j _ _ word _ direction).trans (le_max_left _ _)
        | backgroundRaw l s α =>
          exact (B_base.source_count i sign j _ _ word _ direction).trans (le_max_left _ _)
        | logarithm _ _ _ =>
          exact (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
        | cutoff _ => exact (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim
      source_precision := fun i sign j a ha word hw direction q => by
        cases a with
        | raw s α =>
          exact (min_le_right _ _).trans (H.rawSource_precision i sign j s α ha word hw direction q)
        | background s j' l =>
          exact (min_le_left _ _).trans (B_base.source_precision i sign j _ _ word _ direction q)
        | backgroundRaw l s α =>
          exact (min_le_left _ _).trans (B_base.source_precision i sign j _ _ word _ direction q)
        | logarithm _ _ _ =>
          exact (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
        | cutoff _ => exact (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim
      source_prefactor := fun i sign j a ha word hw direction q => by
        cases a with
        | raw s α =>
          exact (H.rawSource_prefactor i sign j s α ha word hw direction q).trans hraw_le
        | background s j' l =>
          exact (B_base.source_prefactor i sign j _ _ word _ direction q).trans hbase_le
        | backgroundRaw l s α =>
          exact (B_base.source_prefactor i sign j _ _ word _ direction q).trans hbase_le
        | logarithm _ _ _ =>
          exact (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
        | cutoff _ => exact (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim
      source_cost_lower := fun i sign j a ha word hw direction q => by
        cases a with
        | raw s α =>
          exact (min_le_right _ _).trans (H.rawSource_cost_lower i sign j s α ha word hw direction q)
        | background s j' l =>
          exact (min_le_left _ _).trans (B_base.source_cost_lower i sign j _ _ word _ direction q)
        | backgroundRaw l s α =>
          exact (min_le_left _ _).trans (B_base.source_cost_lower i sign j _ _ word _ direction q)
        | logarithm _ _ _ =>
          exact (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
        | cutoff _ => exact (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim }
  U

/-- The fixed displayed normalizations and join data retain the original
base join and its reserved precision before every numerical loss level.
Source: 03-separation.tex:187–204; 04-calculus.tex:416–429. -/
def displayedFixedSourceLossDataOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ)
    (H : DisplayedBaseRawInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base) :
    FixedSourceLossData
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      (displayedUniformBoundsOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H) where
  normalization := displayedNormalization F C γ scaleCoeff scaleRep R ι
    (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
    (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
  joinWeight := B_base.joinWeight
  joinWeight_nonnegative := B_base.joinWeight_nonnegative
  joinReserve := H.joinReserve
  joinReserve_positive := lt_of_lt_of_le B_base.joinReserve_positive H.joinReserve_base
  joinReserve_lt_one := H.joinReserve_lt_one
  join_precision_room := by
    rintro ⟨i, sign, j, a, ha, word, hw, direction, q⟩ j₀ hj
    have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
    cases a with
    | raw s α =>
      obtain ⟨s_b, h1, h2, h3, h4, h5, _⟩ :=
        H.rawSource_join_base i sign j s α ha word hw direction q j₀ hj
      cases h2
      cases h3
      cases h4
      exact (B_base.join_precision_room s_b j₀ h1).trans h5
    | background s j' l =>
      let s_b : PacketSourceIndex B_base.toUniformPacketBounds :=
        ⟨i, sign, j, _, displayedRequested_background F C γ scaleCoeff scaleRep ha, word,
          hWQ.2.2.1 hw, direction, q⟩
      have hbase : s_b.term.mechanism.joinIndex = some j₀ := by
        simpa [PacketSourceIndex.term, displayedUniformBoundsOfBase, displayedOutputSources,
          displayedDecompositionOfBase, displayedSourceOfBase, displayedMechanism_joinIndex,
          s_b] using hj
      exact (B_base.join_precision_room s_b j₀ hbase).trans
        (mul_le_mul_of_nonneg_right H.joinReserve_base
          (mul_pos s_b.term.precision_positive s_b.term.costLower_positive).le)
    | backgroundRaw l s α =>
      let s_b : PacketSourceIndex B_base.toUniformPacketBounds :=
        ⟨i, sign, j, _, displayedRequested_backgroundRaw F C γ scaleCoeff scaleRep h_src ha, word,
          hWQ.2.2.1 hw, direction, q⟩
      have hbase : s_b.term.mechanism.joinIndex = some j₀ := by
        simpa [PacketSourceIndex.term, displayedUniformBoundsOfBase, displayedOutputSources,
          displayedDecompositionOfBase, displayedSourceOfBase, displayedMechanism_joinIndex,
          s_b] using hj
      exact (B_base.join_precision_room s_b j₀ hbase).trans
        (mul_le_mul_of_nonneg_right H.joinReserve_base
          (mul_pos s_b.term.precision_positive s_b.term.costLower_positive).le)
    | logarithm _ _ _ => exact (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
    | cutoff _ => exact (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim

end Hilbert16.ExponentialMonomial
