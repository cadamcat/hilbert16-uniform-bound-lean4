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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildFormulaEvaluation
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
/-!
# Reading the finite isolation formula at its lifted input

Local representatives identify its zeroth jet with the two actual raw
values and the scale of their owning band.
Source: 03-separation.tex:104–112,1065–1102.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies.ChildFormula
open Set Hilbert16.Blueprint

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


end Hilbert16.PackageProofs.FirstLeafProbeFamilies.ChildFormula
