import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceFormulaScope
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.MonomialFormula
/-! # Source valuation jets retain their original evaluated atom jets -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Filter
open scoped Topology

private theorem sourceTaylorFactorFold_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (band : Fin m) (fs : List (Fin m × Space band.val))
    {a : PacketAtom C}
    (ha : a ∈ ((fs.map fun f => PacketFormula.atom
      (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
        PacketFormula.mul (.constant 1)).atoms) :
    ∃ f ∈ fs, a = .backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩ := by
  induction fs with
  | nil => simp [PacketFormula.atoms] at ha
  | cons f fs ih =>
      simp only [List.map_cons, List.foldr_cons, PacketFormula.atoms,
        List.mem_append, List.mem_singleton] at ha
      rcases ha with h | h
      · exact ⟨f, by simp, h⟩
      · obtain ⟨g, hg, hEq⟩ := ih h
        exact ⟨g, by simp [hg], hEq⟩

private theorem sourceBandMonomial_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (band : Fin m) (mu : Space m) {a : PacketAtom C}
    (ha : a ∈ (sourceBandMonomialFormula C sign band mu).atoms) :
    ∃ l : Fin m, a = .background sign band l := by
  unfold sourceBandMonomialFormula at ha
  simp only [PacketFormula.atoms] at ha
  obtain ⟨f, hf, hfa⟩ := (formula_sum_atoms _ a).mp ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
  change a ∈ (triangularSourceScaleFormula C sign band m l).atoms at hfa
  obtain ⟨q, _, hq⟩ := (triangularSourceScaleFormula_scope C sign band m l).2 a hfa
  exact ⟨q, hq⟩

private theorem sourceTaylorTerm_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) {a : PacketAtom C}
    (ha : a ∈ (sourceTaylorTermFormula C sign band tau).atoms) :
    (∃ l : Fin m, a = .background sign band l) ∨
      ∃ f ∈ tau.factors,
        a = .backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩ := by
  change a ∈ ((tau.factors.map fun f => PacketFormula.atom
      (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
        PacketFormula.mul (.constant 1)).atoms ++
    (PacketFormula.sum (List.ofFn fun l : Fin m =>
      PacketFormula.mul (.constant (tau.background l : ℂ))
        (.atom (.background sign band l)))).atoms ++
    (sourceBandMonomialFormula C sign band tau.rate).atoms at ha
  rcases List.mem_append.mp ha with hfacbg | htail
  · rcases List.mem_append.mp hfacbg with hfac | hbg
    · obtain ⟨f, hf, hEq⟩ := sourceTaylorFactorFold_atoms sign band tau.factors hfac
      exact Or.inr ⟨f, hf, hEq⟩
    · have hbgKind : ∃ l : Fin m, a = .background sign band l := by
        rw [formula_sum_atoms] at hbg
        obtain ⟨g, hg, hga⟩ := hbg
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hg
        simp only [PacketFormula.atoms, List.nil_append, List.mem_singleton] at hga
        exact ⟨l, hga⟩
      exact Or.inl hbgKind
  · exact Or.inl (sourceBandMonomial_atoms sign band tau.rate htail)

private theorem sourceTaylorSeriesFormula_atom_origin {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (band : Fin m) (terms : List (TaylorTerm m band.val))
    {a : PacketAtom C} (ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms) :
    (∃ l : Fin m, a = .background sign band l) ∨
      ∃ l : Fin m, ∃ alpha : Space band.val,
        (l, alpha) ∈ termFactors terms ∧
          a = .backgroundRaw l sign ⟨band.castSucc, alpha⟩ := by
  unfold sourceTaylorSeriesFormula at ha
  rw [formula_sum_atoms] at ha
  obtain ⟨f, hf, hfa⟩ := ha
  obtain ⟨tau, htau, hEq⟩ := List.mem_map.mp hf
  rw [← hEq] at hfa
  rcases sourceTaylorTerm_atoms sign band tau hfa with hbg | ⟨f, hf, hraw⟩
  · exact Or.inl hbg
  · exact Or.inr ⟨f.1, f.2, mem_termFactors htau hf, hraw⟩

/-- Taylor scope identifies the atom evaluation's lift with the original band
lift. V.atom_value is equality on open S.domain, so its ambient jets agree
with V.atom_rep there. evaluation_jet_at_representative then identifies those
jets with the original base atom evaluation at the SAME input point.
Source: 04-calculus.tex:95–109,315–367,407–452. -/
theorem taylorSourceRealization_atomJets {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (S : TaylorRoom C sign band terms)
    (V : TaylorSourceRealization S) (hlift : S.room.lift = E.lift sign band)
    {z : ℂ} (hdomains : ∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
      z ∈ a.domain E) (hS : T.input z ∈ S.domain) :
    ∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
      ∀ word : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet word (V.valuation a) (T.input z) =
          (a.evaluation E).jet word z := by
  intro a ha word
  have hliftAtom : (a.evaluation E).lift = E.lift sign band := by
    rcases sourceTaylorSeriesFormula_atom_origin sign band terms ha with
      ⟨l, rfl⟩ | ⟨l, α, _, rfl⟩
    · simpa [PacketAtom.evaluation] using E.background_lift sign band l
    · simpa [PacketAtom.evaluation] using E.backgroundRaw_lift l sign band α
  have htag : a.function.tag (V.atom_rep a ha) = (a.evaluation E).lift :=
    (V.same_lift a ha).trans (hlift.trans hliftAtom.symm)
  let r : RepresentativeAt a.function (a.evaluation E).lift (T.input z) :=
    ⟨V.atom_rep a ha, V.contains a ha hS, htag⟩
  have hvalue : (fun x => V.valuation a x) =ᶠ[𝓝 (T.input z)]
      (fun x => a.function.value (V.atom_rep a ha) x) := by
    filter_upwards [S.domain_open.mem_nhds hS] with x hx
    exact V.atom_value a ha hx
  have hjet := complexIndependentJet_eventuallyEq hvalue word
  calc
    complexIndependentJet word (V.valuation a) (T.input z) =
        complexIndependentJet word (a.function.value (V.atom_rep a ha)) (T.input z) :=
      hjet.self_of_nhds
    _ = (a.evaluation E).jet word z :=
      (evaluation_jet_at_representative (a.evaluation E) (hdomains a ha) r word).symm

end Hilbert16.ExponentialMonomial
