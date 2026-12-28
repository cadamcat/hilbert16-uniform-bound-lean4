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
import Hilbert16.PackageProofs.TerminalIsolation.AtomReadings
import Hilbert16.PackageProofs.TerminalIsolation.IndependentJets
import Hilbert16.PackageProofs.TerminalIsolation.LogCoordinates
import Hilbert16.PackageProofs.TerminalIsolation.TransitionFormula
import Hilbert16.PackageProofs.TerminalIsolation.TransitionScaling
/-!
# The actual finite transition on one common independent neighbourhood

The two formula evaluations use the same lifts. Their representatives agree
on shared atoms, the last free scale is an actual coordinate, and an omitted
selected child is absent from the tree. The resulting identity holds before
path substitution and therefore retains every independent jet.
Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T}

/-- The actual truncation and both native evaluations yield one exact local
scaled transition identity and its independent jets. -/
theorem terminalIsolation_local_scaled_transition
    (sign : Bool) (p : Fin m) (ell : Space m) (a budget : ℝ)
    (lastFree : Fin k) (hlast : F.freeNode lastFree = p)
    (trunc : PrefixTruncation C.tree sign p (prefixCoefficients ell p) budget)
    (hab : a < budget) {ΩS ΩU : Set ℂ}
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) ΩS)
    (Ueval : FormulaEvaluation E
      (PacketFormula.transition sign p (prefixCoefficients ell p) trunc.terms.toList) ΩU)
    {z : ℂ} (hzS : z ∈ ΩS) (hzU : z ∈ ΩU)
    (hzRoom : z ∈ (T.geometry.room sign p).domain) :
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ atom ∈ (PacketFormula.transition sign p (prefixCoefficients ell p)
          trunc.terms.toList).atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v atom) W) ∧
      (∀ word, Ueval.jet word z = complexIndependentJet word
        ((PacketFormula.transition sign p (prefixCoefficients ell p)
          trunc.terms.toList).eval v) (T.input z)) ∧
      (∀ atom ∈ (PacketFormula.transition sign p (prefixCoefficients ell p)
          trunc.terms.toList).atoms, ∀ word,
        complexIndependentJet word (v atom) (T.input z) = (atom.evaluation E).jet word z) ∧
      ∀ word, S.jet word z = complexIndependentJet word
        (fun x => Complex.exp ((a : ℂ) * x (Fin.natAdd n lastFree)) *
          (PacketFormula.transition sign p (prefixCoefficients ell p)
            trunc.terms.toList).eval v x +
          ((trunc.terms.toList.filter (· ≠ a)).map fun (c : ℝ) =>
            Complex.exp (((a - c : ℝ) : ℂ) * x (Fin.natAdd n lastFree)) *
              v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) x).sum)
        (T.input z) := by
  classical
  let terms := trunc.terms.toList
  obtain ⟨WS, vS, hWS, hxWS, hatomsS, _, hjetS⟩ := S.local_formula z hzS
  obtain ⟨WU, vU, hWU, hxWU, hatomsU, _, hjetU⟩ := Ueval.local_formula z hzU
  have hlogAtom : PacketAtom.logarithm (C := C) sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefixIso : PacketAtom.raw (C := C) sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hselectedAtom : PacketAtom.raw (C := C) sign
      (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefixTr : PacketAtom.raw (C := C) sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms := by
    simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.sum]
  obtain ⟨U0, hU0, hxU0, hU0sub, hcoord⟩ := terminalLogReading_coordinate_subset z sign p
    lastFree hlast WS vS hWS hxWS hatomsS hlogAtom hzRoom
  let W := U0 ∩ WU
  have hW : IsOpen W := hU0.inter hWU
  have hxW : T.input z ∈ W := ⟨hxU0, hxWU⟩
  have hWWS : W ⊆ WS := fun x hx => hU0sub hx.1
  have hWWU : W ⊆ WU := fun _ hx => hx.2
  have hoverlap : ∀ atom, atom ∈ (childIsolationFormula C sign p ell a).atoms →
      atom ∈ (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms →
      Set.EqOn (vS atom) (vU atom) (WS ∩ WU) := by
    intro atom h1 h2 x hx
    obtain ⟨r₁, htag₁, hdom₁, heq₁⟩ := hatomsS atom h1
    obtain ⟨r₂, htag₂, hdom₂, heq₂⟩ := hatomsU atom h2
    exact (heq₁ hx.1).trans ((atom.function.overlap r₁ r₂
      (htag₁.trans htag₂.symm) ⟨hdom₁ hx.1, hdom₂ hx.2⟩).trans (heq₂ hx.2).symm)
  have hprefixEq : ∀ x ∈ W,
      vS (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x =
        vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x :=
    fun _ hx => hoverlap _ hprefixIso hprefixTr ⟨hWWS hx, hWWU hx⟩
  have hlogTerm : ∀ x ∈ W, ∀ c ∈ terms,
      Complex.exp (vU (.logarithm sign p p) x) = x (Fin.natAdd n lastFree) := by
    intro x hx c hc
    have heq := hoverlap _ hlogAtom
      (terminalTransition_log_atom_mem (C := C) sign p (prefixCoefficients ell p) terms hc)
      ⟨hWWS hx, hWWU hx⟩
    rw [← heq]
    exact hcoord hx.1
  have hselectedEq : ∀ x ∈ W, a ∈ terms →
      vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x =
        vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x := by
    intro x hx ha
    exact hoverlap _ hselectedAtom
      (terminalTransition_child_atom_mem (C := C) sign p (prefixCoefficients ell p) terms ha)
      ⟨hWWS hx, hWWU hx⟩
  have hselectedZero : a ∉ terms → ∀ x ∈ W,
      vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x = 0 := by
    intro ha x hx
    have hnotChild : a ∉ C.tree.children sign p (prefixCoefficients ell p) := by
      intro hchild
      exact ha (Finset.mem_toList.mpr ((trunc.exact_terms a).mpr
        ⟨hchild, hab.trans trunc.deeper⟩))
    obtain ⟨r, _, hdom, heq⟩ := hatomsS _ hselectedAtom
    exact (heq (hWWS hx)).trans (C.absent_raw sign p (prefixCoefficients ell p) a
      hnotChild r x (hdom (hWWS hx)))
  have hpoint : ∀ x ∈ W,
      (childIsolationFormula C sign p ell a).eval vS x =
      Complex.exp ((a : ℂ) * x (Fin.natAdd n lastFree)) *
        (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval vU x +
        ((terms.filter (· ≠ a)).map fun (c : ℝ) =>
          Complex.exp (((a - c : ℝ) : ℂ) * x (Fin.natAdd n lastFree)) *
            vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) x).sum := by
    intro x hx
    exact terminalIsolation_scaled_transition_identity vS vU sign p ell a terms
      (Finset.nodup_toList trunc.terms) x (x (Fin.natAdd n lastFree))
      (hcoord hx.1) (fun c hc => hlogTerm x hx c hc) (hprefixEq x hx)
      (fun ha => hselectedEq x hx ha) (fun ha => hselectedZero ha x hx)
  refine ⟨W, vU, hW, hxW, ?_, hjetU, ?_, ?_⟩
  · intro atom ha
    obtain ⟨r, _, hdom, heq⟩ := hatomsU atom ha
    exact terminalReading_contDiffOn (fun x hx => hdom (hWWU hx))
      (fun x hx => heq (hWWU hx))
  · intro atom ha word
    exact terminalAtomReading_jet Ueval hzU hWU hxWU hatomsU ha word
  · intro word
    rw [hjetS word]
    exact terminalIndependentJet_eqOn_open hW hpoint word hxW

end Hilbert16.PackageProofs.TerminalIsolation
