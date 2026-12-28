import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
/-!
# ScalarBudget

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem childIsolation_jet_sub_scaled_transition {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D) {z : ℂ}
    (hz : z ∈ D) (terms : List ℝ) (hnd : terms.Nodup) (ha : a ∈ terms) :
    let Z := Complex.exp ((E.logarithm sign p p).jet [] z)
    S.jet [] z -
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
            (atomJetReading E z) (T.input z) =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z).sum := by
  intro Z
  have hjet := childIsolation_jet_eq_reading sign p ell a S hz
  have hZ : Complex.exp ((atomJetReading E z) (.logarithm sign p p) (T.input z)) = Z := by
    unfold Z
    simp [atomJetReading, PacketAtom.evaluation]
  have hsplit := childIsolation_sub_scaled_transition (atomJetReading E z) sign p ell a
    terms hnd ha (T.input z)
  rw [hjet]
  suffices
      (childIsolationFormula C sign p ell a).eval (atomJetReading E z) (T.input z) -
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
            (atomJetReading E z) (T.input z) =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          (atomJetReading E z)
            (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) (T.input z)).sum by
    rw [this]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro t _
    simp [atomJetReading, PacketAtom.evaluation]
  rw [← hZ]
  exact hsplit

def transitionTerm {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : ℝ) : PacketFormula C :=
  .mul
    (.exp (.mul (.constant (-(t : ℂ)))
      (.exp (.atom (.logarithm sign j j)))))
    (.atom (.raw sign (PacketLabel.child j α t)))

theorem transition_eq_term_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketFormula.transition sign j α terms =
      (PacketFormula.sub (PacketFormula.atom (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (PacketFormula.sum (terms.map (transitionTerm (C := C) sign j α))) : PacketFormula C) := by
  unfold PacketFormula.transition transitionTerm
  rfl

theorem sum_atoms_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {fs : List (PacketFormula C)}
    {f : PacketFormula C} {a : PacketAtom C} (hf : f ∈ fs) (ha : a ∈ f.atoms) :
    a ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with hfg | hgs
    · subst hfg
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_left _ ha
    · simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_right _ (ih hgs)

theorem transitionTerm_log_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : ℝ) :
    PacketAtom.logarithm (C := C) sign j j ∈
      (transitionTerm (C := C) sign j α t).atoms := by
  simp [transitionTerm, PacketFormula.atoms]

theorem transitionTerm_child_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : ℝ) :
    PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
      (transitionTerm (C := C) sign j α t).atoms := by
  simp [transitionTerm, PacketFormula.atoms]

theorem transition_of_term_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) {t : ℝ} {a : PacketAtom C}
    (ht : t ∈ terms) (ha : a ∈ (transitionTerm (C := C) sign j α t).atoms) :
    a ∈ (PacketFormula.transition (C := C) sign j α terms).atoms := by
  rw [transition_eq_term_sum]
  have hmap : transitionTerm (C := C) sign j α t ∈
      terms.map (transitionTerm (C := C) sign j α) :=
    List.mem_map_of_mem ht
  have hsum := sum_atoms_mem hmap ha
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  exact List.mem_append_right _ hsum

theorem transition_prefix_mem_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := C) sign j α terms).atoms := by
  rw [transition_eq_term_sum]
  simp only [PacketFormula.sub, PacketFormula.neg]
  exact List.mem_append_left _ (by simp [PacketFormula.atoms])

theorem transition_empty_jet_at_reading {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {D : Set ℂ}
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    (S : FormulaEvaluation E (PacketFormula.transition sign p α terms) D) {z : ℂ}
    (hz : z ∈ D) :
    S.jet [] z =
      (PacketFormula.transition sign p α terms).eval (atomJetReading E z) (T.input z) := by
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms S hz
  rw [hv]
  rw [transition_eval, transition_eval]
  have hprefix :
      v (.raw sign ⟨p.castSucc, α⟩) (T.input z) =
        (atomJetReading E z) (.raw sign ⟨p.castSucc, α⟩) (T.input z) := by
    rw [hatom _ (transition_prefix_mem_atoms sign p α terms)]
    simp [atomJetReading, PacketAtom.evaluation]
  rw [hprefix]
  refine congrArg (fun s =>
      (atomJetReading E z) (.raw sign ⟨p.castSucc, α⟩) (T.input z) - s) ?_
  refine congrArg List.sum (List.map_congr_left ?_)
  intro t ht
  have hlog := hatom _
    (transition_of_term_mem sign p α terms ht (transitionTerm_log_mem sign p α t))
  have hchild := hatom _
    (transition_of_term_mem sign p α terms ht (transitionTerm_child_mem sign p α t))
  rw [hlog, hchild]
  simp [atomJetReading, PacketAtom.evaluation]

theorem childIsolation_jet_sub_transition_jet {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (terms : List ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (U : FormulaEvaluation E
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms) D)
    {z : ℂ} (hz : z ∈ D) (hnd : terms.Nodup) (ha : a ∈ terms) :
    let Z := Complex.exp ((E.logarithm sign p p).jet [] z)
    S.jet [] z - Complex.exp ((a : ℂ) * Z) * U.jet [] z =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z).sum := by
  intro Z
  rw [transition_empty_jet_at_reading sign p (prefixCoefficients ell p) terms U hz]
  exact childIsolation_jet_sub_scaled_transition sign p ell a S hz terms hnd ha

theorem childIsolation_jet_sub_transition_scale {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ) (terms : List ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (U : FormulaEvaluation E
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms) D)
    {z : ℂ} (hzD : z ∈ D) (hz : z ∈ (T.geometry.room sign p).collar) (hnd : terms.Nodup)
    (ha : a ∈ terms) :
    S.jet [] z -
        Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
          U.jet [] z =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * (T.geometry.determination sign p).scale p z) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z).sum := by
  have hZ : Complex.exp ((E.logarithm sign p p).jet [] z) =
      (T.geometry.determination sign p).scale p z := by
    rw [E.logarithm_identity sign p p z hz.1, BandDetermination.scale]
  rw [← hZ]
  exact childIsolation_jet_sub_transition_jet sign p ell a terms S U hzD hnd ha

theorem norm_list_sum_le (xs : List ℂ) :
    ‖xs.sum‖ ≤ (xs.map fun z => ‖z‖).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le z zs.sum).trans (add_le_add le_rfl ih)

theorem childIsolation_empty_collar_norm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ) (terms : List ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (U : FormulaEvaluation E
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms) D)
    {z : ℂ} (hzD : z ∈ D) (hz : z ∈ (T.geometry.room sign p).collar)
    (hthin : (1 + T.geometry.error.value z.re) * T.path.rate p z.re *
        (T.geometry.room sign p).collarWidth z.re ≤
          T.geometry.epsilon p / (2 * T.path.rate p z.re))
    (hnd : terms.Nodup) (ha : a ∈ terms) (budget K : ℝ) (hbudget : a ≤ budget)
    (hK : 0 ≤ K)
    (htail : ‖U.jet [] z‖ ≤ K * Real.exp
        (-budget * ((T.geometry.determination sign p).scale p z).re)) :
    ‖S.jet [] z‖ ≤
      K * Real.exp (-(budget - a) *
          (Real.exp (-T.geometry.error.value z.re) * T.geometry.epsilon p / 2) *
          T.path.joinCost p z.re) +
        ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) *
              (T.geometry.determination sign p).scale p z) *
            (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum := by
  have hsplit := childIsolation_jet_sub_transition_scale sign p ell a terms S U hzD hz hnd ha
  set scale := (T.geometry.determination sign p).scale p z
  have hsum : S.jet [] z =
      Complex.exp ((a : ℂ) * scale) * U.jet [] z +
        ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
          Complex.exp (((a - t : ℝ) : ℂ) * scale) *
            (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z).sum := by
    have hre : S.jet [] z =
        (S.jet [] z - Complex.exp ((a : ℂ) * scale) * U.jet [] z) +
          Complex.exp ((a : ℂ) * scale) * U.jet [] z := by ring
    rw [hre, hsplit]
    ring
  rw [hsum]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ ?_
  · exact thin_collar_scaled_remainder_const T.geometry sign p z hz hthin budget a K
      hbudget hK (U.jet [] z) htail
  · have hnorm := norm_list_sum_le
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * scale) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z)
    simpa only [List.map_map, Function.comp_def] using hnorm

/-- The retained transition is bounded on its collar in the forward window.
Source: 03-separation.tex:132–147; 04-calculus.tex:46–77,101–109. -/
theorem uniformTransition_collar_jet {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) (i : ι) (hderiv : [] ∈ R.derivatives) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).collar)
    (hwin : (A.test i).InWindow H z.re) :
    ‖(U.evaluation i).jet [] z‖ ≤
      K * Real.exp (-t.budget *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
  U.estimate i [] hderiv z
    ⟨BandRoom.collar_subset_fringe ((A.test i).geometry.room t.sign t.band) hz, hwin⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
