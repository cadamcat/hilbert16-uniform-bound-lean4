import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
/-!
# Complete source decompositions of the frame polynomial

Source: 03-separation.tex:174–205; 04-calculus.tex:101–127,305–313,407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Every requested source has uniform bounds and an actual product or inherited origin. -/
structure FrameSourceContract (A : PacketTuple C s) (p : PacketPolynomial s)
    {Rin Rout : PacketRequest m n k b} {ι : Type}
    {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
    {Ectx : ∀ i, PacketEvaluation C (Tin.test i)}
    {Ein : ∀ e i, PacketEvaluation (A.core e) (Tin.test i)}
    (Bctx : DifferentiatedPacketBounds Tin Ectx)
    (Bin : ∀ e, DifferentiatedPacketBounds Tin (Ein e))
    (Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i))
    (H : RateThreshold m) (lam c : ℝ) where
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  prefactorBound : ℝ
  prefactorBound_positive : 0 < prefactorBound
  sources : ∀ i sign (j : Fin m) a, RequestedSourceObject Rout sign j a →
    ∀ word ∈ Rout.derivatives, ∀ direction,
      SourceDecomposition (Eout i) sign j a word direction H
  origin : ∀ i sign j a ha word hw direction q,
    (∃ t : FrameProductSourceTerm A p Bin Eout i sign j H lam c,
      t.term = (sources i sign j a ha word hw direction).source q) ∨
    (∃ t : FrameInheritedSourceTerm A p Bctx Eout i sign j H,
      t.term = (sources i sign j a ha word hw direction).source q)
  source_count : ∀ i sign j a ha word hw direction,
    (sources i sign j a ha word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j a ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j a ha word hw direction).source q).precision
  source_prefactor : ∀ i sign j a ha word hw direction q,
    ((sources i sign j a ha word hw direction).source q).prefactor ≤ prefactorBound
  source_cost_lower : ∀ i sign j a ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j a ha word hw direction).source q).costLower

/-- Combine actual raw products and inherited backgrounds, keeping their exact source origins. -/
def frameSourceContractOfParts (A : PacketTuple C s) (p : PacketPolynomial s)
    {Rin Rout : PacketRequest m n k b} {ι : Type}
    {Tin : ControlledPacketTests F b Rin ι} {Tout : ControlledPacketTests F b Rout ι}
    {Ectx : ∀ i, PacketEvaluation C (Tin.test i)}
    {Ein : ∀ e i, PacketEvaluation (A.core e) (Tin.test i)}
    {Bctx : DifferentiatedPacketBounds Tin Ectx}
    {Bin : ∀ e, DifferentiatedPacketBounds Tin (Ein e)}
    {Eout : ∀ i, PacketEvaluation (framePolyCore A p) (Tout.test i)}
    {H : RateThreshold m} {lam c : ℝ}
    (raw : FrameRawSourceContract A p Bin Eout H lam c)
    (inherited : FrameInheritedSourceContract A p Bctx Eout H) :
    FrameSourceContract A p Bctx Bin Eout H lam c := by
  classical
  have entries : ∀ i sign (j : Fin m) a (ha : RequestedSourceObject Rout sign j a)
      word (hw : word ∈ Rout.derivatives) direction,
      ∃ D : SourceDecomposition (Eout i) sign j a word direction H,
        D.count ≤ max raw.sourceCount Bctx.sourceCount ∧
        (∀ q, min raw.sourcePrecision Bctx.sourcePrecision ≤ (D.source q).precision) ∧
        (∀ q, (D.source q).prefactor ≤ max raw.prefactorBound Bctx.constant) ∧
        (∀ q, min raw.sourcePrecision Bctx.sourcePrecision ≤ (D.source q).costLower) ∧
        ∀ q,
          (∃ t : FrameProductSourceTerm A p Bin Eout i sign j H lam c,
            t.term = D.source q) ∨
          (∃ t : FrameInheritedSourceTerm A p Bctx Eout i sign j H,
            t.term = D.source q) := by
    intro i sign j a ha word hw direction
    rcases ha with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hα⟩
    · refine ⟨raw.sources i sign j α hα word hw direction,
        (raw.source_count i sign j α hα word hw direction).trans (le_max_left _ _),
        ?_, ?_, ?_, ?_⟩
      · intro q
        exact (min_le_left _ _).trans (raw.source_precision i sign j α hα word hw direction q)
      · intro q
        exact (raw.source_prefactor i sign j α hα word hw direction q).trans (le_max_left _ _)
      · intro q
        exact (min_le_left _ _).trans (raw.source_cost_lower i sign j α hα word hw direction q)
      · intro q
        exact Or.inl ⟨raw.product i sign j α hα word hw direction q,
          raw.product_term i sign j α hα word hw direction q⟩
    · let a : PacketAtom C := .background sign j l
      have ha : RequestedSourceObject Rout sign j (frameContextAtom A p a) :=
        Or.inr (Or.inl ⟨l, rfl⟩)
      have hn : ∀ sign α, a ≠ .raw sign α := by intros; simp [a]
      refine ⟨inherited.sources i sign j a ha hn word hw direction,
        (inherited.source_count i sign j a ha hn word hw direction).trans (le_max_right _ _),
        ?_, ?_, ?_, ?_⟩
      · intro q
        exact (min_le_right _ _).trans
          (inherited.source_precision i sign j a ha hn word hw direction q)
      · intro q
        exact (inherited.source_prefactor i sign j a ha hn word hw direction q).trans
          (le_max_right _ _)
      · intro q
        exact (min_le_right _ _).trans
          (inherited.source_cost_lower i sign j a ha hn word hw direction q)
      · intro q
        exact Or.inr ⟨inherited.inherited i sign j a ha hn word hw direction q,
          inherited.inherited_term i sign j a ha hn word hw direction q⟩
    · let a : PacketAtom C := .backgroundRaw l sign ⟨j.castSucc, α⟩
      have ha : RequestedSourceObject Rout sign j (frameContextAtom A p a) :=
        Or.inr (Or.inr ⟨l, α, rfl, hα⟩)
      have hn : ∀ sign α, a ≠ .raw sign α := by intros; simp [a]
      refine ⟨inherited.sources i sign j a ha hn word hw direction,
        (inherited.source_count i sign j a ha hn word hw direction).trans (le_max_right _ _),
        ?_, ?_, ?_, ?_⟩
      · intro q
        exact (min_le_right _ _).trans
          (inherited.source_precision i sign j a ha hn word hw direction q)
      · intro q
        exact (inherited.source_prefactor i sign j a ha hn word hw direction q).trans
          (le_max_right _ _)
      · intro q
        exact (min_le_right _ _).trans
          (inherited.source_cost_lower i sign j a ha hn word hw direction q)
      · intro q
        exact Or.inr ⟨inherited.inherited i sign j a ha hn word hw direction q,
          inherited.inherited_term i sign j a ha hn word hw direction q⟩
  exact {
    sourceCount := max raw.sourceCount Bctx.sourceCount
    sourcePrecision := min raw.sourcePrecision Bctx.sourcePrecision
    sourcePrecision_positive := lt_min raw.sourcePrecision_positive Bctx.sourcePrecision_positive
    prefactorBound := max raw.prefactorBound Bctx.constant
    prefactorBound_positive := raw.prefactorBound_positive.trans_le (le_max_left _ _)
    sources := fun i sign j a ha word hw direction =>
      (entries i sign j a ha word hw direction).choose
    origin := fun i sign j a ha word hw direction =>
      (entries i sign j a ha word hw direction).choose_spec.2.2.2.2
    source_count := fun i sign j a ha word hw direction =>
      (entries i sign j a ha word hw direction).choose_spec.1
    source_precision := fun i sign j a ha word hw direction =>
      (entries i sign j a ha word hw direction).choose_spec.2.1
    source_prefactor := fun i sign j a ha word hw direction =>
      (entries i sign j a ha word hw direction).choose_spec.2.2.1
    source_cost_lower := fun i sign j a ha word hw direction =>
      (entries i sign j a ha word hw direction).choose_spec.2.2.2.1 }

end Hilbert16.FramePolynomial
