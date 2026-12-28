import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
/-!
# Uniform raw source decompositions with their input origins

Source: 03-separation.tex:174–204; 04-calculus.tex:305–313,407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem sum_get_products {β : Type*} (L : List β) (g : β → ℂ) :
    (∑ q : Fin L.length, g (L.get q)) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    change (∑ q : Fin (tl.length + 1), g ((a :: tl).get q)) = ((a :: tl).map g).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

/-- Uniform raw decompositions, retaining the product and its input source for every entry.
All requested main labels include their owned occurrences.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:95–109,407–452. -/
structure FrameRawSourceContract (A : PacketTuple C s) (p : PacketPolynomial s)
    {Rin Rout : PacketRequest m n k b} {ι : Type}
    {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
    {Ein : ∀ e i, PacketEvaluation (A.core e) (Tin.test i)}
    (Bin : ∀ e, DifferentiatedPacketBounds Tin (Ein e))
    (Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i))
    (H : RateThreshold m) (lam c : ℝ) where
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  prefactorBound : ℝ
  prefactorBound_positive : 0 < prefactorBound
  sources : ∀ i sign (j : Fin m) (α : Space j.val),
    Rout.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ Rout.derivatives, ∀ direction,
      SourceDecomposition (Eout i) sign j (.raw sign ⟨j.castSucc, α⟩) word direction H
  product : ∀ i sign j α hα word hw direction,
    Fin (sources i sign j α hα word hw direction).count →
      FrameProductSourceTerm A p Bin Eout i sign j H lam c
  product_term : ∀ i sign j α hα word hw direction q,
    (product i sign j α hα word hw direction q).term =
      (sources i sign j α hα word hw direction).source q
  source_count : ∀ i sign j α hα word hw direction,
    (sources i sign j α hα word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j α hα word hw direction q,
    sourcePrecision ≤ ((sources i sign j α hα word hw direction).source q).precision
  source_prefactor : ∀ i sign j α hα word hw direction q,
    ((sources i sign j α hα word hw direction).source q).prefactor ≤ prefactorBound
  source_cost_lower : ∀ i sign j α hα word hw direction q,
    sourcePrecision ≤ ((sources i sign j α hα word hw direction).source q).costLower

/-- A finite list of supported products gives the actual raw defect decomposition. -/
def frameRawDecompositionOfProducts (A : PacketTuple C s) (p : PacketPolynomial s)
    {Rin Rout : PacketRequest m n k b} {ι : Type}
    {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
    {Ein : ∀ e i, PacketEvaluation (A.core e) (Tin.test i)}
    {Bin : ∀ e, DifferentiatedPacketBounds Tin (Ein e)}
    {Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i)}
    {H : RateThreshold m} {lam c : ℝ} {i : ι} {sign : Bool} {j : Fin m}
    (α : Space j.val) (hα : Rout.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (terms : List (FrameProductSourceTerm A p Bin Eout i sign j H lam c))
    (hsum : ∀ z ∈ (Tout.test i).mainRegion Rout H sign j α,
      z ∈ (Eout i).domain sign ⟨j.castSucc, α⟩ ∧
      liftedDefect ((Eout i).raw sign ⟨j.castSucc, α⟩) word direction z =
        (terms.map fun t => t.term.value z).sum)
    (hroot : j.val = 0 → terms.length = 0) :
    SourceDecomposition (Eout i) sign j (.raw sign ⟨j.castSucc, α⟩) word direction H where
  count := terms.length
  source := fun q => (terms.get q).term
  atom_domain := fun z hz => (hsum z hz).1
  exact_sum := fun z hz => (hsum z hz).2.trans (sum_get_products terms _).symm
  root_count := hroot

end Hilbert16.FramePolynomial
