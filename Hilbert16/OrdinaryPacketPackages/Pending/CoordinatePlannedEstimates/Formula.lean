import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-! # Background transitions of the coordinate overlay

A background transition formula uses only background, logarithm and
background-raw atoms. The coordinate core shares those atoms with the base, so
the base transition, read on the coordinate overlay evaluation, is a background
transition of the coordinate leaf with the same truncation.
Source: 04-calculus.tex:141–158,228–231. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.CoordinatePlannedEstimates

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### Flag formulas of the coordinate core -/

def atomToCore {P : RealPacketField Tag F n b} {j : Fin n} :
    PacketAtom (coordinateCore P j) → PacketAtom P.core
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

def formulaToCore {P : RealPacketField Tag F n b} {j : Fin n} :
    PacketFormula (coordinateCore P j) → PacketFormula P.core
  | .constant c => .constant c
  | .coordinate idx => .coordinate idx
  | .atom a => .atom (atomToCore a)
  | .add f g => .add (formulaToCore f) (formulaToCore g)
  | .mul f g => .mul (formulaToCore f) (formulaToCore g)
  | .inv f => .inv (formulaToCore f)
  | .exp f => .exp (formulaToCore f)
  | .differentiate slot f => .differentiate slot (formulaToCore f)

theorem mem_atoms_formulaToCore {P : RealPacketField Tag F n b} {j : Fin n}
    (a : PacketAtom (coordinateCore P j)) (f : PacketFormula (coordinateCore P j))
    (ha : a ∈ f.atoms) : atomToCore a ∈ (formulaToCore f).atoms := by
  induction f with
  | constant c => cases ha
  | coordinate idx => cases ha
  | atom a' =>
    simp only [formulaToCore, PacketFormula.atoms, List.mem_singleton] at ha ⊢
    subst ha
    rfl
  | add f g ihf ihg =>
    simp only [formulaToCore, PacketFormula.atoms, List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | mul f g ihf ihg =>
    simp only [formulaToCore, PacketFormula.atoms, List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (ihf ha)
    · exact Or.inr (ihg ha)
  | inv f ih =>
    simp only [formulaToCore, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | exp f ih =>
    simp only [formulaToCore, PacketFormula.atoms] at ha ⊢
    exact ih ha
  | differentiate slot f ih =>
    simp only [formulaToCore, PacketFormula.atoms] at ha ⊢
    exact ih ha

theorem eval_formulaToCore {P : RealPacketField Tag F n b} {j : Fin n}
    (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (coordinateCore P j)) (x : ComplexSpace (n + k)) :
    (formulaToCore f).eval v x = f.eval (fun a => v (atomToCore a)) x := by
  induction f generalizing x with
  | constant c => rfl
  | coordinate idx => rfl
  | atom a => rfl
  | add f g ihf ihg =>
    simp only [PacketFormula.eval, formulaToCore]
    exact congrArg₂ HAdd.hAdd (ihf x) (ihg x)
  | mul f g ihf ihg =>
    simp only [PacketFormula.eval, formulaToCore]
    exact congrArg₂ HMul.hMul (ihf x) (ihg x)
  | inv f ih =>
    simp only [PacketFormula.eval, formulaToCore]
    exact congrArg Inv.inv (ih x)
  | exp f ih =>
    simp only [PacketFormula.eval, formulaToCore]
    exact congrArg Complex.exp (ih x)
  | differentiate slot f ih =>
    simp only [PacketFormula.eval, formulaToCore]
    have heq : (formulaToCore f).eval v = f.eval (fun a => v (atomToCore a)) := funext ih
    rw [heq]

theorem regularAt_formulaToCore {P : RealPacketField Tag F n b} {j : Fin n}
    (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (coordinateCore P j)) (x : ComplexSpace (n + k)) :
    (formulaToCore f).RegularAt v x ↔ f.RegularAt (fun a => v (atomToCore a)) x := by
  induction f with
  | constant c => rfl
  | coordinate idx => rfl
  | atom a => rfl
  | add f g ihf ihg =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    exact and_congr ihf ihg
  | mul f g ihf ihg =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    exact and_congr ihf ihg
  | inv f ih =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    have heq : (formulaToCore f).eval v x = f.eval (fun a => v (atomToCore a)) x :=
      eval_formulaToCore v f x
    exact and_congr ih (by rw [heq])
  | exp f ih =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    exact ih
  | differentiate slot f ih =>
    simp only [PacketFormula.RegularAt, formulaToCore]
    exact ih

theorem formulaToCore_sum {P : RealPacketField Tag F n b} {j : Fin n}
    (fs : List (PacketFormula (coordinateCore P j))) :
    formulaToCore (PacketFormula.sum fs) = PacketFormula.sum (fs.map formulaToCore) := by
  induction fs with
  | nil => rfl
  | cons head tail ih =>
    simp only [PacketFormula.sum, List.foldr_cons, List.map_cons]
    change PacketFormula.add (formulaToCore head) (formulaToCore (PacketFormula.sum tail)) =
      PacketFormula.add (formulaToCore head) (PacketFormula.sum (List.map formulaToCore tail))
    rw [ih]

theorem formulaToCore_backgroundTransition {P : RealPacketField Tag F n b} {j : Fin n}
    (l : Fin m) (sign : Bool) (band : Fin m) (terms : List ℝ) :
    formulaToCore (PacketFormula.backgroundTransition (C := coordinateCore P j) l sign band terms) =
      PacketFormula.backgroundTransition (C := P.core) l sign band terms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg, formulaToCore]
  congr 1
  rw [formulaToCore_sum]
  congr 1
  induction terms with
  | nil => rfl
  | cons _ as ih =>
    simp only [PacketFormula.sum, List.foldr_cons, List.map_cons]
    exact congrArg₂ PacketFormula.add rfl ih

theorem mem_sum_atoms {C : PacketCore Tag F n b} {fs : List (PacketFormula C)}
    {a : PacketAtom C} (ha : a ∈ (PacketFormula.sum fs).atoms) :
    ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil =>
    simp only [PacketFormula.sum, List.foldr_nil, PacketFormula.atoms, List.not_mem_nil] at ha
  | cons f fs ih =>
    have ha' : a ∈ f.atoms ∨ a ∈ (PacketFormula.sum fs).atoms := by
      simpa [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.mem_append] using ha
    rcases ha' with hfa | hfs
    · exact ⟨f, List.mem_cons_self, hfa⟩
    · obtain ⟨g, hg, hga⟩ := ih hfs
      exact ⟨g, List.mem_cons_of_mem f hg, hga⟩

theorem mem_atoms_backgroundTransition {C : PacketCore Tag F n b} {l : Fin m}
    {sign : Bool} {band : Fin m} {terms : List ℝ} {a : PacketAtom C}
    (ha : a ∈ (PacketFormula.backgroundTransition l sign band terms).atoms) :
    a = PacketAtom.background sign band l ∨ a = PacketAtom.logarithm sign band band ∨
      ∃ γ : ℝ, a = PacketAtom.backgroundRaw l sign (PacketLabel.child band 0 γ) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg at ha
  rw [PacketFormula.atoms, List.mem_append] at ha
  rcases ha with ha | ha
  · rw [PacketFormula.atoms, List.mem_singleton] at ha
    exact Or.inl ha
  · simp only [PacketFormula.atoms, List.nil_append] at ha
    obtain ⟨f, hf, hfa⟩ := mem_sum_atoms ha
    obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hf
    simp only [PacketFormula.atoms, List.mem_append, List.nil_append, List.mem_singleton] at hfa
    rcases hfa with hfa | hfa
    · exact Or.inr (Or.inl hfa)
    · exact Or.inr (Or.inr ⟨γ, hfa⟩)

theorem backgroundTransition_not_raw {P : RealPacketField Tag F n b} {j : Fin n}
    {l : Fin m} {sign : Bool} {band : Fin m} {terms : List ℝ}
    {a : PacketAtom (coordinateCore P j)}
    (ha : a ∈ (PacketFormula.backgroundTransition (C := coordinateCore P j) l sign band terms).atoms)
    (sign' : Bool) (α : PacketLabel m) : a ≠ PacketAtom.raw sign' α := by
  intro heq
  rcases mem_atoms_backgroundTransition ha with h | h | ⟨γ, h⟩
  · rw [h] at heq
    cases heq
  · rw [h] at heq
    cases heq
  · rw [h] at heq
    cases heq

theorem coord_atom_domain {P : RealPacketField Tag F n b} {j : Fin n}
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    (a : PacketAtom (coordinateCore P j)) :
    PacketAtom.domain (coordinateOverlayEvaluation P j hPO E) a =
      PacketAtom.domain
        (E.weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)))
        (atomToCore a) := by
  cases a <;> rfl

def formulaEvaluationToCoord {P : RealPacketField Tag F n b} {j : Fin n}
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    {f : PacketFormula P.core} {D : Set ℂ}
    (ev : FormulaEvaluation
      (E.weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO))) f D)
    {f' : PacketFormula (coordinateCore P j)} (heq : formulaToCore f' = f)
    (hflag : ∀ a ∈ f'.atoms, ∀ sign α, a ≠ PacketAtom.raw sign α) :
    FormulaEvaluation (coordinateOverlayEvaluation P j hPO E) f' D where
  atom_domains := by
    intro a ha
    have haQ := mem_atoms_formulaToCore a f' ha
    rw [heq] at haQ
    have hsub := ev.atom_domains (atomToCore a) haQ
    rw [coord_atom_domain hPO E a]
    exact hsub
  jet := ev.jet
  local_formula := by
    intro z hz
    obtain ⟨W, v, hW, hzW, hrep, hreg, hjet⟩ := ev.local_formula z hz
    refine ⟨W, fun a => v (atomToCore a), hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      have haQ := mem_atoms_formulaToCore a f' ha
      rw [heq] at haQ
      obtain ⟨r, htag, hdom, hval⟩ := hrep (atomToCore a) haQ
      cases a with
      | raw sign α => exact (hflag (PacketAtom.raw sign α) ha sign α rfl).elim
      | backgroundRaw l sign α => exact ⟨r, htag, hdom, hval⟩
      | background sign band node => exact ⟨r, htag, hdom, hval⟩
      | logarithm sign band node => exact ⟨r, htag, hdom, hval⟩
      | cutoff c => exact ⟨r, htag, hdom, hval⟩
    · intro x hx
      rw [← regularAt_formulaToCore v f' x, heq]
      exact hreg x hx
    · intro word
      rw [hjet word]
      have heval : (formulaToCore f').eval v = f'.eval (fun a => v (atomToCore a)) :=
        funext (eval_formulaToCore v f')
      rw [← heval, heq]

def transportBackground {P : RealPacketField Tag F n b} {j : Fin n}
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {ι : Type} {A : ControlledPacketTests F b O ι}
    {E : ∀ i, PacketEvaluation P.core (A.test i)}
    {l : Fin m} {sign : Bool} {band : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition A E l sign band M H K) :
    UniformBackgroundTransition (coordinateOverlayFamily hPO A)
      (fun i => coordinateOverlayEvaluation P j hPO (E i)) l sign band M H K :=
  let hov := PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)
  let Uw := U.weaken hov rfl
  { truncation := Uw.truncation
    cutoff_positive := Uw.cutoff_positive
    truncation_terms := Uw.truncation_terms
    evaluation := fun i =>
      formulaEvaluationToCoord hPO (E i) (Uw.evaluation i)
        (formulaToCore_backgroundTransition l sign band Uw.truncation.terms.toList)
        (fun _ ha sign' α => backgroundTransition_not_raw ha sign' α)
    estimate := Uw.estimate
    zero_child := Uw.zero_child }

end Hilbert16.OrdinaryPacketPackages.CoordinatePlannedEstimates
