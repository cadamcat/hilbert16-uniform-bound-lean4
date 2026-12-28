import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierTerms3
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.FormulaEvaluation
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.LaterTerms2
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget3
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget4
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
/-!
# TransitionAlgebra

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem transition_child_mem_atoms (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) {t : ℝ} (ht : t ∈ terms) :
    PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
      (PacketFormula.transition (C := C) sign j α terms).atoms :=
  transition_of_term_mem sign j α terms ht (transitionTerm_child_mem sign j α t)

theorem list_mapped_sum_le {α : Type*} (l : List α) (f : α → ℝ) {M : ℝ}
    (h : ∀ t ∈ l, f t ≤ M) : (l.map f).sum ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    have ht : f t ≤ M := h t (by simp)
    have hts := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have hlen : ((t :: ts).length : ℝ) = (ts.length : ℝ) + 1 := by
      simp [List.length_cons, Nat.cast_add]
    calc
      ((t :: ts).map f).sum = f t + (ts.map f).sum := by simp
      _ ≤ M + (ts.length : ℝ) * M := add_le_add ht hts
      _ = ((t :: ts).length : ℝ) * M := by rw [hlen]; ring

theorem transition_jet_on_collar (hist : V.History) (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) {D : Set ℂ}
    (U : FormulaEvaluation ((V.state hist).evaluation ())
      (PacketFormula.transition sign p α terms) D)
    {z : ℂ} (hzD : z ∈ D)
    (hz : z ∈ (((V.state hist).family.test ()).geometry.room sign p).collar) :
    U.jet [] z =
      (((V.state hist).evaluation ()).raw sign ⟨p.castSucc, α⟩).jet [] z -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) *
              (((V.state hist).family.test ()).geometry.determination sign p).scale p z) *
            (((V.state hist).evaluation ()).raw sign
              (PacketLabel.child p α t)).jet [] z).sum := by
  let T := (V.state hist).family.test ()
  let E := (V.state hist).evaluation ()
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms U hzD
  rw [hv, transition_eval v sign p α terms (T.input z)]
  have hprefix : v (PacketAtom.raw sign ⟨p.castSucc, α⟩) (T.input z) =
      (E.raw sign ⟨p.castSucc, α⟩).jet [] z := by
    rw [hatom _ (transition_prefix_mem_atoms sign p α terms)]
    simp [PacketAtom.evaluation]
    rfl
  rw [hprefix]
  refine congrArg (fun s => (E.raw sign ⟨p.castSucc, α⟩).jet [] z - s) ?_
  refine congrArg List.sum (List.map_congr_left ?_)
  intro t ht
  rw [hatom _ (transition_of_term_mem sign p α terms ht (transitionTerm_log_mem sign p α t)),
    hatom _ (transition_of_term_mem sign p α terms ht (transitionTerm_child_mem sign p α t))]
  simp only [PacketAtom.evaluation]
  rw [E.logarithm_identity sign p p z hz.1, ← BandDetermination.scale]

theorem isolation_absent_collar_norm (hist : V.History) {p : Fin m} {ell : Space m}
    (sign : Bool) (a budget K : ℝ) {H : RateThreshold m}
    (Tr : UniformTransition (V.state hist).family (V.state hist).evaluation
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    {D : Set ℂ} (S : FormulaEvaluation ((V.state hist).evaluation ())
      (childIsolationFormula C sign p ell a) D)
    {z : ℂ} (hz : z ∈ (((V.state hist).family.test ()).geometry.room sign p).collar)
    (hzD : z ∈ D)
    (hthin : (1 + ((V.state hist).family.test ()).geometry.error.value z.re) *
        ((V.state hist).family.test ()).path.rate p z.re *
        (((V.state hist).family.test ()).geometry.room sign p).collarWidth z.re ≤
          ((V.state hist).family.test ()).geometry.epsilon p /
            (2 * ((V.state hist).family.test ()).path.rate p z.re))
    (hmiss : a ∉ C.tree.children sign p (prefixCoefficients ell p))
    (hnot : a ∉ Tr.truncation.terms.toList)
    (hderiv : [] ∈ (V.state hist).request.derivatives)
    (hwin : ((V.state hist).family.test ()).InWindow H z.re)
    (hbudget : a ≤ budget) (hK : 0 ≤ K) :
    ‖S.jet [] z‖ ≤
      K * Real.exp (-(budget - a) *
          (Real.exp (-((V.state hist).family.test ()).geometry.error.value z.re) *
            ((V.state hist).family.test ()).geometry.epsilon p / 2) *
          ((V.state hist).family.test ()).path.joinCost p z.re) +
        ((Tr.truncation.terms.toList.filter (· ≠ a)).map fun (t : ℝ) =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) *
              (((V.state hist).family.test ()).geometry.determination sign p).scale p z) *
            (((V.state hist).evaluation ()).raw sign
              (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum := by
  let T := (V.state hist).family.test ()
  let E := (V.state hist).evaluation ()
  let α := prefixCoefficients ell p
  let terms := Tr.truncation.terms.toList
  let scale := (T.geometry.determination sign p).scale p z
  let prefixJet := (E.raw sign ⟨p.castSucc, α⟩).jet [] z
  let rawJet : ℝ → ℂ := fun t => (E.raw sign (PacketLabel.child p α t)).jet [] z
  let U := formulaEvaluation_subset (Tr.evaluation ())
    (fun w (hw : w ∈ T.admittedRegion H sign p .collar) =>
      (⟨BandRoom.collar_subset_fringe (T.geometry.room sign p) hw.1, hw.2⟩ :
        w ∈ T.admittedRegion H sign p .fringe))
  have htail : ‖U.jet [] z‖ ≤ K * Real.exp
      (-budget * ((T.geometry.determination sign p).scale p z).re) :=
    uniformTransition_collar_jet Tr () hderiv hz hwin
  have hchildAtom : PacketAtom.raw sign (PacketLabel.child p α a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms,
      List.mem_cons, α]
  have hzChild : z ∈ E.domain sign (PacketLabel.child p α a) := by
    simpa [PacketAtom.domain] using S.atom_domains _ hchildAtom hzD
  obtain ⟨_W, r, _, hzW, _, hlocal⟩ :=
    (E.raw sign (PacketLabel.child p α a)).locally_represented z hzChild
  obtain ⟨hin, hjets⟩ := hlocal z ⟨hzW, hzChild⟩
  have hval0 := C.absent_raw sign p α a hmiss r (T.input z) hin
  have hchild0 : (E.raw sign (PacketLabel.child p α a)).jet [] z = 0 := by
    rw [hjets []]
    simp only [complexIndependentJet]
    exact hval0
  have hS0 : S.jet [] z = Complex.exp ((a : ℂ) * scale) * prefixJet := by
    rw [childIsolation_empty_geometric_on sign p ell a S hzD hz, hchild0, sub_zero]
  have hU := transition_jet_on_collar hist sign p α terms U
    (⟨hz, hwin⟩ : z ∈ T.admittedRegion H sign p .collar) hz
  have hfactor : Complex.exp ((a : ℂ) * scale) * prefixJet =
      Complex.exp ((a : ℂ) * scale) * U.jet [] z +
        (terms.map fun t => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
    rw [hU]
    have hsum : Complex.exp ((a : ℂ) * scale) *
        (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum =
        (terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
      rw [list_mul_sum]
      simp only [List.map_map, Function.comp_def]
      refine congrArg List.sum ?_
      refine List.map_congr_left ?_
      intro t _
      rw [← mul_assoc, scaled_child_factor]
    have hrw : Complex.exp ((a : ℂ) * scale) *
        (prefixJet - (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum) =
        Complex.exp ((a : ℂ) * scale) * prefixJet -
          Complex.exp ((a : ℂ) * scale) *
            (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * scale) * rawJet t).sum := by
      ring
    rw [hrw, hsum]
    ring
  have hsumEq : S.jet [] z =
      Complex.exp ((a : ℂ) * scale) * U.jet [] z +
        (terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t).sum := by
    rw [hS0]
    exact hfactor
  have hfilter : terms.filter (· ≠ a) = terms := filter_ne_of_not_mem hnot
  rw [hsumEq, hfilter]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ ?_
  · exact thin_collar_scaled_remainder_const T.geometry sign p z hz hthin budget a K
      hbudget hK (U.jet [] z) htail
  · have hnorm := norm_list_sum_le
      (terms.map fun t => Complex.exp (((a - t : ℝ) : ℂ) * scale) * rawJet t)
    simpa only [List.map_map, Function.comp_def] using hnorm

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
