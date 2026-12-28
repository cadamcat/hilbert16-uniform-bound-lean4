import Hilbert16.Blueprint.Elimination.Monomials.AnchorBackgroundJets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `CurrentScaleChart`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A physical chart before pullback through an ill-conditioned prefix.
Its backgrounds are bounded on its domains and their jets are bounded near the
anchors, one finite request at a time, on radii that may depend on the order,
while its
scale functions satisfy the exact flag relations on the domains. The room about
the anchors is fixed, except in the declared anchored free inputs, whose
absolute room may depend on the anchor (no fixed free neighborhood is intended).
Source: `02-flags.tex:563–568`; `04-calculus.tex:227–229`;
`05-elimination.tex:96–98,115–173`. -/
structure CurrentScaleChart {m k : ℕ} (F : FlagSignature m k) (n : ℕ) where
  flag : FlagSequence F
  saturated : Saturated flag
  point : ℕ → Space (n + k)
  domain : ℕ → Set (Space (n + k))
  domain_open : ∀ q, IsOpen (domain q)
  room : ℝ
  room_positive : 0 < room
  anchoredFree : Set (Fin k)
  freeRoom : ℕ → ℝ
  freeRoom_positive : ∀ q, 0 < freeRoom q
  room_inside : ∀ q x, dist x (point q) < room →
    (∀ i ∈ anchoredFree, dist (x (Fin.natAdd n i)) (point q (Fin.natAdd n i)) < freeRoom q) →
    x ∈ domain q
  background : ℕ → Space (n + k) → Space m
  background_jets : AnchorBackgroundJets background domain point
  background_anchor : ∀ q, background q (point q) = flag.background q
  scale : ℕ → Space (n + k) → Space m
  scale_smooth : ∀ q, ContDiffOn ℝ ⊤ (scale q) (domain q)
  positive : ∀ q x, x ∈ domain q → ∀ i, 0 < scale q x i
  anchor_scale : ∀ q, scale q (point q) = flag.scale q
  free_scale : ∀ q x, x ∈ domain q → ∀ i,
    scale q x (F.freeNode i) = x (Fin.natAdd n i)
  dependent_scale : ∀ q x, x ∈ domain q → ∀ i, i ∉ Set.range F.freeNode →
    Real.log (scale q x i) = ∑ j, F.coefficient i j * scale q x j + background q x i
