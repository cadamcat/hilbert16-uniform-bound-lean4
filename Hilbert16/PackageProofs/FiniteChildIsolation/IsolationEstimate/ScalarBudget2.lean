import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget1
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

theorem eval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons]
    rw [← PacketFormula.sum, ih]

theorem childIsolationFormula_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (x : ComplexSpace (n + k)) :
    (childIsolationFormula C sign p ell a).eval v x =
      Complex.exp ((a : ℂ) * Complex.exp (v (.logarithm sign p p) x)) *
        v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x -
      v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x := by
  unfold childIsolationFormula PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  ring

theorem formulaEvaluation_empty_at_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C}
    {D : Set ℂ} (S : FormulaEvaluation E f D) {z : ℂ} (hz : z ∈ D) :
    ∃ v : PacketAtom C → ComplexSpace (n + k) → ℂ,
      S.jet [] z = f.eval v (T.input z) ∧
        ∀ a ∈ f.atoms, v a (T.input z) = (a.evaluation E).jet [] z := by
  obtain ⟨W, v, _, hzW, hatoms, _, hjet⟩ := S.local_formula z hz
  refine ⟨v, by simpa [complexIndependentJet] using hjet [], ?_⟩
  intro a ha
  obtain ⟨r, htag, hWdom, heq⟩ := hatoms a ha
  have hin : T.input z ∈ a.function.domain r := hWdom hzW
  obtain ⟨W', s, _, hzW', hs, hlocal⟩ := (a.evaluation E).locally_represented z
    (S.atom_domains a ha hz)
  have hrep' : (a.evaluation E).jet [] z = a.function.value r (T.input z) := by
    have hjet := (hlocal z ⟨hzW', S.atom_domains a ha hz⟩).2 []
    simp only [complexIndependentJet] at hjet
    rw [hjet]
    exact a.function.overlap s r (hs.trans htag.symm)
      ⟨(hlocal z ⟨hzW', S.atom_domains a ha hz⟩).1, hin⟩
  rw [heq hzW, ← hrep']

def formulaEvaluation_subset {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C}
    {D D' : Set ℂ} (S : FormulaEvaluation E f D) (hsub : D' ⊆ D) :
    FormulaEvaluation E f D' where
  atom_domains := fun a ha => hsub.trans (S.atom_domains a ha)
  jet := S.jet
  local_formula := fun z hz => S.local_formula z (hsub hz)

theorem childIsolation_empty_scalar {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {D : Set ℂ}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D) {z : ℂ}
    (hz : z ∈ D) :
    S.jet [] z =
      Complex.exp ((a : ℂ) * Complex.exp ((E.logarithm sign p p).jet [] z)) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms S hz
  rw [hv, childIsolationFormula_eval]
  have hlog : PacketAtom.logarithm sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefix : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchild : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  rw [hatom _ hlog, hatom _ hprefix, hatom _ hchild]
  simp [PacketAtom.evaluation]

theorem childIsolation_empty_geometric {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a)
      (T.geometry.room sign p).collar) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).collar) :
    S.jet [] z =
      Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
  rw [childIsolation_empty_scalar sign p ell a S hz,
    E.logarithm_identity sign p p z hz.1, BandDetermination.scale]

/-- The same identity for an isolation evaluation on any domain through a collar point. -/
theorem childIsolation_empty_geometric_on {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {D : Set ℂ} (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D) {z : ℂ}
    (hzD : z ∈ D) (hz : z ∈ (T.geometry.room sign p).collar) :
    S.jet [] z =
      Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
  rw [childIsolation_empty_scalar sign p ell a S hzD,
    E.logarithm_identity sign p p z hz.1, BandDetermination.scale]

def atomJetReading {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (z : ℂ) :
    PacketAtom C → ComplexSpace (n + k) → ℂ :=
  fun a _ => (a.evaluation E).jet [] z

theorem childIsolation_jet_eq_reading {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D) {z : ℂ}
    (hz : z ∈ D) :
    S.jet [] z =
      (childIsolationFormula C sign p ell a).eval (atomJetReading E z) (T.input z) := by
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms S hz
  rw [hv, childIsolationFormula_eval, childIsolationFormula_eval]
  have hlog : PacketAtom.logarithm sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefix : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchild : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  rw [hatom _ hlog, hatom _ hprefix, hatom _ hchild]
  simp [atomJetReading, PacketAtom.evaluation]

theorem scaled_child_factor {Z : ℂ} {a t : ℝ} :
    Complex.exp ((a : ℂ) * Z) * Complex.exp ((-(t : ℂ)) * Z) =
      Complex.exp (((a - t : ℝ) : ℂ) * Z) := by
  rw [← Complex.exp_add]
  congr 1
  have hsub : ((a - t : ℝ) : ℂ) = (a : ℂ) + -(t : ℂ) := by
    simp [sub_eq_add_neg]
  calc (a : ℂ) * Z + (-(t : ℂ)) * Z
      = ((a : ℂ) + -(t : ℂ)) * Z := by ring
    _ = ((a - t : ℝ) : ℂ) * Z := by rw [← hsub]

theorem transition_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign p α terms).eval v x =
      v (.raw sign ⟨p.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
            v (.raw sign (PacketLabel.child p α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, eval_sum, List.map_map, Function.comp_def]
  ring

theorem list_mul_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map (fun z => c * z)).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons, mul_add, ih]

theorem filter_ne_of_not_mem {a : ℝ} {l : List ℝ} (h : a ∉ l) :
    l.filter (· ≠ a) = l := by
  rw [List.filter_eq_self]
  intro c hc
  exact decide_eq_true (fun hca => h (hca ▸ hc))

theorem filter_cons_ne {a t : ℝ} {ts : List ℝ} (ht : t ≠ a) :
    (t :: ts).filter (· ≠ a) = t :: ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_true ht]
  rfl

theorem filter_cons_eq {a : ℝ} {ts : List ℝ} :
    (a :: ts).filter (· ≠ a) = ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_false (fun h => h rfl)]
  rfl

theorem sum_selected_split (f : ℝ → ℂ) (a : ℝ) (terms : List ℝ)
    (hnd : terms.Nodup) (ha : a ∈ terms) :
    (terms.map f).sum = f a + ((terms.filter (· ≠ a)).map f).sum := by
  induction terms with
  | nil => cases ha
  | cons t ts ih =>
    have hcons := List.nodup_cons.mp hnd
    by_cases ht : t = a
    · have hnot : a ∉ ts := fun ha' => hcons.1 (ht ▸ ha')
      rw [List.map_cons, List.sum_cons, show t = a from ht, filter_cons_eq,
        filter_ne_of_not_mem hnot]
    · have ha' : a ∈ ts := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm ht
        · exact h
      rw [List.map_cons, List.sum_cons, filter_cons_ne ht, List.map_cons,
        List.sum_cons, ih hcons.2 ha']
      ring

theorem childIsolation_sub_scaled_transition {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (terms : List ℝ) (hnd : terms.Nodup) (ha : a ∈ terms)
    (x : ComplexSpace (n + k)) :
    let Z := Complex.exp (v (.logarithm sign p p) x)
    (childIsolationFormula C sign p ell a).eval v x -
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v x =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum := by
  intro Z
  rw [childIsolationFormula_eval, transition_eval]
  set S := v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x
  set raw := fun (t : ℝ) =>
    v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x
  set E := Complex.exp ((a : ℂ) * Z)
  set sumNeg := (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * Z) * raw t).sum
  set factor := fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t
  have hscaled : E * sumNeg = (terms.map factor).sum := by
    unfold sumNeg factor
    rw [list_mul_sum]
    simp only [List.map_map, Function.comp_def]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro t _
    rw [← mul_assoc, scaled_child_factor]
  have hsplit := sum_selected_split factor a terms hnd ha
  have hfactor : factor a = raw a := by
    simp [factor, sub_self, zero_mul, Complex.exp_zero]
  have hdiff : E * S - raw a - E * (S - sumNeg) = E * sumNeg - raw a := by ring
  rw [hdiff, hscaled, hsplit, hfactor]
  ring

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
