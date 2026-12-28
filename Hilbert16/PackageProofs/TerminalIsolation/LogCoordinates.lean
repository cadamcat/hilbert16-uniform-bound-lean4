import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.FormulaReadings
/-!
# The free scale in local logarithm representatives

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem terminalLogReading_exponential_coordinate {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D : Set ℂ} (z : ℂ) (sign : Bool) (p : Fin m) (lastFree : Fin k)
    (hlast : F.freeNode lastFree = p) (W : Set (ComplexSpace (n + k)))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hatoms : ∀ atom ∈ f.atoms, ∃ r : atom.function.Representative,
      atom.function.tag r = (atom.evaluation E).lift ∧ W ⊆ atom.function.domain r ∧
        Set.EqOn (v atom) (atom.function.value r) W)
    (hlogAtom : PacketAtom.logarithm sign p p ∈ f.atoms)
    (hroomSign : z ∈ (T.geometry.room sign p).domain) :
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ T.input z ∈ U ∧
      Set.EqOn (fun x => Complex.exp (v (.logarithm sign p p) x))
        (fun x => x (Fin.natAdd n lastFree)) U := by
  classical
  have hlogRep : ∀ i : Fin m, ∃ r : (C.logarithm sign p i).Representative,
      T.input z ∈ (C.logarithm sign p i).domain r ∧
        (C.logarithm sign p i).tag r = (E.logarithm sign p i).lift := by
    intro i
    obtain ⟨Wᵢ, r, _, hzWᵢ, htag, hrep⟩ :=
      (E.logarithm sign p i).locally_represented z hroomSign
    obtain ⟨hin, _⟩ := hrep z ⟨hzWᵢ, hroomSign⟩
    exact ⟨r, hin, htag⟩
  choose rlog hlogDomain hlogTag using hlogRep
  have hbackgroundRep : ∀ i : Fin m,
      ∃ r : (C.background sign p i).Representative,
        T.input z ∈ (C.background sign p i).domain r ∧
          (C.background sign p i).tag r = (E.background sign p i).lift := by
    intro i
    obtain ⟨Wᵢ, r, _, hzWᵢ, htag, hrep⟩ :=
      (E.background sign p i).locally_represented z hroomSign
    obtain ⟨hin, _⟩ := hrep z ⟨hzWᵢ, hroomSign⟩
    exact ⟨r, hin, htag⟩
  choose rbackground hbackgroundDomain hbackgroundTag using hbackgroundRep
  let U := (W ∩ (⋂ i : Fin m, (C.logarithm sign p i).domain (rlog i))) ∩
    (⋂ i : Fin m, (C.background sign p i).domain (rbackground i))
  have hlogOpen : IsOpen
      (⋂ i : Fin m, (C.logarithm sign p i).domain (rlog i)) :=
    isOpen_iInter_of_finite fun i => (C.logarithm sign p i).domain_open (rlog i)
  have hbackgroundOpen : IsOpen
      (⋂ i : Fin m, (C.background sign p i).domain (rbackground i)) :=
    isOpen_iInter_of_finite fun i => (C.background sign p i).domain_open (rbackground i)
  have hU : IsOpen U := (hW.inter hlogOpen).inter hbackgroundOpen
  have hxU : T.input z ∈ U := by
    refine ⟨⟨hxW, ?_⟩, ?_⟩
    · exact Set.mem_iInter.mpr hlogDomain
    · exact Set.mem_iInter.mpr hbackgroundDomain
  have hlogSelected := hatoms (.logarithm sign p p) hlogAtom
  obtain ⟨rSelected, htagSelected, hdomainSelected, heqSelected⟩ := hlogSelected
  have htagSelected' : (C.logarithm sign p p).tag rSelected =
      (E.logarithm sign p p).lift := by
    simpa [PacketAtom.function, PacketAtom.evaluation] using htagSelected
  have htagOverlap := (hlogTag p).trans htagSelected'.symm
  have hselectedDomain : T.input z ∈
      (C.logarithm sign p p).domain rSelected :=
    hdomainSelected hxW
  have hselectedValueEq : ∀ x ∈ U,
      v (.logarithm sign p p) x =
        (C.logarithm sign p p).value (rlog p) x := by
    intro x hx
    have hsame := (C.logarithm sign p p).overlap (rlog p) rSelected
      htagOverlap ⟨(mem_iInter.mp hx.1.2) p, hdomainSelected hx.1.1⟩
    exact (heqSelected hx.1.1).trans hsame.symm
  let logsAt (x : ComplexSpace (n + k)) (hx : x ∈ U) :
      ∀ i, RepresentativeAt (C.logarithm sign p i) (E.lift sign p) x :=
    fun i => ⟨rlog i, (mem_iInter.mp hx.1.2) i,
      (hlogTag i).trans (E.logarithm_lift sign p i)⟩
  let backgroundsAt (x : ComplexSpace (n + k)) (hx : x ∈ U) :
      ∀ i, RepresentativeAt (C.background sign p i) (E.lift sign p) x :=
    fun i => ⟨rbackground i, (mem_iInter.mp hx.2) i,
      (hbackgroundTag i).trans (E.background_lift sign p i)⟩
  refine ⟨U, hU, hxU, ?_⟩
  intro x hx
  have hflag := (C.flag_identity sign p (E.lift sign p) x
    (logsAt x hx) (backgroundsAt x hx)).1 lastFree
  have hflagP : Complex.exp ((C.logarithm sign p p).value (rlog p) x) =
      x (Fin.natAdd n lastFree) := by
    have hflag' := hflag
    rw [hlast] at hflag'
    simpa only [logsAt, RepresentativeAt.value] using hflag'
  calc
    Complex.exp (v (.logarithm sign p p) x) =
        Complex.exp ((C.logarithm sign p p).value (rlog p) x) :=
      congrArg Complex.exp (hselectedValueEq x hx)
    _ = x (Fin.natAdd n lastFree) := hflagP

theorem terminalLogReading_coordinate_subset {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} (z : ℂ) (sign : Bool) (p : Fin m) (lastFree : Fin k)
    (hlast : F.freeNode lastFree = p) (W : Set (ComplexSpace (n + k)))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hatoms : ∀ atom ∈ f.atoms, ∃ r : atom.function.Representative,
      atom.function.tag r = (atom.evaluation E).lift ∧ W ⊆ atom.function.domain r ∧
        Set.EqOn (v atom) (atom.function.value r) W)
    (hlogAtom : PacketAtom.logarithm sign p p ∈ f.atoms)
    (hroomSign : z ∈ (T.geometry.room sign p).domain) :
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ T.input z ∈ U ∧ U ⊆ W ∧
      Set.EqOn (fun x => Complex.exp (v (.logarithm sign p p) x))
        (fun x => x (Fin.natAdd n lastFree)) U := by
  obtain ⟨U0, hU0, hxU0, hEq⟩ := terminalLogReading_exponential_coordinate (D := Set.univ)
    z sign p lastFree hlast W v hW hxW hatoms hlogAtom hroomSign
  refine ⟨U0 ∩ W, hU0.inter hW, ⟨hxU0, hxW⟩, Set.inter_subset_right, ?_⟩
  intro x hx
  exact hEq hx.1

end Hilbert16.PackageProofs.TerminalIsolation
