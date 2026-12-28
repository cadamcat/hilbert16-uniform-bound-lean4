import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities1
/-!
# Retained join identities and bounds

Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Filter Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem joinCost_eq_of_same_path {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) (i : Fin m) (u : ℝ) :
    T.path.joinCost i u = U.path.joinCost i u := by
  have hlog : T.path.referenceLog = U.path.referenceLog := h.2.1
  simp [FreePath.joinCost, FreePath.scale, FreePath.rate, hlog]

theorem lifted_empty_jet_eq
    {g : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input₁ input₂ : ℂ → ComplexSpace (n + k)}
    (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (hlift : E₁.lift = E₂.lift) (hinput : input₁ = input₂)
    {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, _, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, _, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have hlocal₁ := hrep₁ z ⟨hzW₁, hz₁⟩
  have hlocal₂ := hrep₂ z ⟨hzW₂, hz₂⟩
  have hdom₂ : input₁ z ∈ g.domain r₂ := by simpa [hinput] using hlocal₂.1
  have hvalue : g.value r₁ (input₁ z) = g.value r₂ (input₁ z) :=
    g.overlap r₁ r₂ (htag₁.trans (hlift.trans htag₂.symm)) ⟨hlocal₁.1, hdom₂⟩
  have hjet₂ : E₂.jet [] z = g.value r₂ (input₁ z) := by
    have h := hlocal₂.2 []
    simpa only [complexIndependentJet, hinput] using h
  calc
    E₁.jet [] z = g.value r₁ (input₁ z) := by
      simpa only [complexIndependentJet] using hlocal₁.2 []
    _ = g.value r₂ (input₁ z) := hvalue
    _ = E₂.jet [] z := hjet₂.symm

theorem eventually_ready_list {P : FreePath F} (l : List (RateExpression m × ℝ)) :
    (∀ e ∈ l, Tendsto (fun u => e.1.eval P u) atTop atTop) →
    ∃ U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ e ∈ l, e.2 ≤ e.1.eval P u := by
  induction l with
  | nil =>
      intro _
      exact ⟨0, fun _ _ _ he => by simp at he⟩
  | cons e l ih =>
      intro hdiv
      obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp
        ((hdiv e (by simp)).eventually (eventually_ge_atTop e.2))
      obtain ⟨U₂, hU₂⟩ := ih (fun e' he' => hdiv e' (by simp [he']))
      refine ⟨max U₁ U₂, fun u hu e' he' => ?_⟩
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact hU₁ u (le_trans (le_max_left _ _) hu)
      · exact hU₂ u (le_trans (le_max_right _ _) hu) e' hmem

theorem eventually_ready_threshold {P : FreePath F} (H : RateThreshold m)
    (hdiv : ∀ e ∈ H.comparisons, Tendsto (fun u => e.1.eval P u) atTop atTop) :
    ∃ U₀ : ℝ, ∀ u, U₀ ≤ u → H.Ready P u := by
  obtain ⟨U₀, hU₀⟩ := eventually_ready_list H.comparisons hdiv
  exact ⟨U₀, fun u hu e he => hU₀ u hu e he⟩

theorem eventually_ready_of_family {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R Unit} (H : RateThreshold m)
    (hexpr : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∀ᶠ u in atTop, H.Ready (A.test ()).path u := by
  obtain ⟨U₀, hU₀⟩ := eventually_ready_threshold H (fun e he => by
    obtain ⟨t, ht, hte⟩ := hexpr e he
    rw [hte]
    exact A.comparisons_diverge () t ht)
  exact eventually_atTop.2 ⟨U₀, fun u hu => hU₀ u hu⟩

private def hasNoDerivatives : PacketFormula C → Prop
  | .constant _ => True
  | .coordinate _ => True
  | .atom _ => True
  | .add f g => hasNoDerivatives f ∧ hasNoDerivatives g
  | .mul f g => hasNoDerivatives f ∧ hasNoDerivatives g
  | .inv f => hasNoDerivatives f
  | .exp f => hasNoDerivatives f
  | .differentiate _ _ => False

theorem eval_eq_of_atom_values (f : PacketFormula C)
    (v w : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) (hnd : hasNoDerivatives f)
    (hval : ∀ a ∈ f.atoms, v a x = w a x) : f.eval v x = f.eval w x := by
  induction f with
  | constant c => rfl
  | coordinate j => rfl
  | atom a =>
      simp only [PacketFormula.eval]
      exact hval a (by simp [PacketFormula.atoms])
  | add f g ihf ihg =>
      rcases hnd with ⟨hf, hg⟩
      have hleft : ∀ a ∈ f.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      have hright : ∀ a ∈ g.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      simp only [PacketFormula.eval, ihf hf hleft, ihg hg hright]
  | mul f g ihf ihg =>
      rcases hnd with ⟨hf, hg⟩
      have hleft : ∀ a ∈ f.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      have hright : ∀ a ∈ g.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      simp only [PacketFormula.eval, ihf hf hleft, ihg hg hright]
  | inv f ih =>
      have hsub : ∀ a ∈ f.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      simp only [PacketFormula.eval, ih hnd hsub]
  | exp f ih =>
      have hsub : ∀ a ∈ f.atoms, v a x = w a x := by
        intro a ha
        exact hval a (by simp [PacketFormula.atoms, ha])
      simp only [PacketFormula.eval, ih hnd hsub]
  | differentiate slot f ih => exact False.elim hnd

theorem zero_jet_eq_of_lifts
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    {f : PacketFormula C} {X Y : Set ℂ}
    (A : FormulaEvaluation E f X) (B : FormulaEvaluation E' f Y)
    {z : ℂ} (hzX : z ∈ X) (hzY : z ∈ Y)
    (hinput : T.input z = U.input z)
    (hlift : ∀ a ∈ f.atoms, (a.evaluation E).lift = (a.evaluation E').lift)
    (hnd : hasNoDerivatives f) : A.jet [] z = B.jet [] z := by
  obtain ⟨W, v, _, hxW, hrepresentatives, _, hjet⟩ := A.local_formula z hzX
  obtain ⟨W', w, _, hxW', hrepresentatives', _, hjet'⟩ := B.local_formula z hzY
  have hvalues : ∀ a ∈ f.atoms, v a (T.input z) = w a (T.input z) := by
    intro a ha
    obtain ⟨r, htag, hdomain, heq⟩ := hrepresentatives a ha
    obtain ⟨s, htag', hdomain', heq'⟩ := hrepresentatives' a ha
    have htagEq : a.function.tag r = a.function.tag s := by
      calc
        a.function.tag r = (a.evaluation E).lift := htag
        _ = (a.evaluation E').lift := hlift a ha
        _ = a.function.tag s := htag'.symm
    have hxW'common : T.input z ∈ W' := by rw [hinput]; exact hxW'
    calc
      v a (T.input z) = a.function.value r (T.input z) := heq hxW
      _ = a.function.value s (T.input z) :=
        a.function.overlap r s htagEq ⟨hdomain hxW, hdomain' hxW'common⟩
      _ = w a (T.input z) := (heq' hxW'common).symm
  have hjetA : A.jet [] z = f.eval v (T.input z) := by
    simpa only [complexIndependentJet] using hjet []
  have hjetB : B.jet [] z = f.eval w (U.input z) := by
    simpa only [complexIndependentJet] using hjet' []
  rw [hjetA, hjetB, ← hinput]
  exact eval_eq_of_atom_values f v w (T.input z) hnd hvalues

theorem sum_atoms_mem (fs : List (PacketFormula C)) {a : PacketAtom C}
    (ha : a ∈ (PacketFormula.sum fs).atoms) : ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms] at ha
  | cons f fs ih =>
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms,
        List.mem_append] at ha
      rcases ha with ha | ha
      · exact ⟨f, by simp, ha⟩
      · rcases ih ha with ⟨g, hg, hga⟩
        exact ⟨g, by simp [hg], hga⟩

theorem normalization_atom_mem (sign : Bool) (j : Fin m) (ν : Space m)
    {a : PacketAtom C} (ha : a ∈ (PacketFormula.normalization sign j ν).atoms) :
    ∃ i, a = .logarithm sign j i := by
  change a ∈ (PacketFormula.sum (List.ofFn (fun i : Fin m =>
    PacketFormula.mul (.constant (ν i : ℂ))
      (.exp (.atom (.logarithm sign j i)))))).atoms at ha
  obtain ⟨f, hf, hfa⟩ := sum_atoms_mem _ ha
  rcases List.mem_ofFn.mp hf with ⟨i, hi⟩
  rw [← hi] at hfa
  have hEq : a = .logarithm sign j i := by
    simpa [PacketFormula.atoms] using hfa
  exact ⟨i, hEq⟩

theorem sum_hasNoDerivatives (fs : List (PacketFormula C))
    (hfs : ∀ f ∈ fs, hasNoDerivatives f) :
    hasNoDerivatives (PacketFormula.sum fs) := by
  induction fs with
  | nil => simp [PacketFormula.sum, hasNoDerivatives]
  | cons f fs ih =>
      have hf : hasNoDerivatives f := hfs f (by simp)
      have htail : ∀ g ∈ fs, hasNoDerivatives g := by
        intro g hg
        exact hfs g (by simp [hg])
      simpa [PacketFormula.sum, hasNoDerivatives] using And.intro hf (ih htail)

theorem normalization_hasNoDerivatives (sign : Bool) (j : Fin m) (ν : Space m) :
    hasNoDerivatives (PacketFormula.normalization (C := C) sign j ν) := by
  simp only [PacketFormula.normalization, hasNoDerivatives]
  apply sum_hasNoDerivatives
  intro f hf
  rcases List.mem_ofFn.mp hf with ⟨i, rfl⟩
  simp [hasNoDerivatives]

theorem coupledFormula_hasNoDerivatives (sign : Bool) (j p : Fin m)
    (ell : Space m) :
    hasNoDerivatives (coupledFormula (C := C) sign j p ell) := by
  unfold coupledFormula
  change True ∧ hasNoDerivatives
    (PacketFormula.normalization (C := C) sign j
      (fun i => if j ≤ i ∧ i < p then ell i else 0))
  exact ⟨trivial, normalization_hasNoDerivatives sign j _⟩

theorem coupledFormula_atom_shape (sign : Bool) (j p : Fin m) (ell : Space m)
    {a : PacketAtom C} (ha : a ∈ (coupledFormula sign j p ell).atoms) :
    a = .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ ∨
      ∃ i, a = .logarithm sign j i := by
  simp only [coupledFormula, PacketFormula.atoms, PacketFormula.normalization,
    List.mem_append, List.mem_singleton] at ha
  rcases ha with hraw | hlog
  · exact Or.inl hraw
  · exact Or.inr (normalization_atom_mem sign j _ hlog)


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
