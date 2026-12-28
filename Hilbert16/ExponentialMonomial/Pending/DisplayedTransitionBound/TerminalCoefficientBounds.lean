import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.Retest.FormalArray
/-! # Uniform ordinary jets of requested terminal background coefficients -/

noncomputable section

open Classical Set
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The single compact source room bounds every requested terminal background
coefficient and every requested sublist jet, uniformly over independent inputs. -/
theorem displayedTerminalBackground_jets_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (u : PacketDomainUse m), u ∈ displayedRoomUses F C γ scaleCoeff R →
        ∀ (l : Fin m), u.backgroundNode = some l → ∀ hleaf : u.label.1.val = m,
        ∀ word ∈ Q.derivatives, ∀ x : ComplexSpace (n + k),
          ordinaryProjection x ∈ Q.ordinary.larger →
          SubJetBound (fun y =>
            ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label hleaf)).value
              (ordinaryProjection y)) x word D := by
  obtain ⟨Kc, hKc, hKdom, hsource⟩ :=
    displayedSourceRoom_larger_subset_compact F C γ scaleCoeff scaleRep R
  have hQK : Q.ordinary.larger ⊆ Kc :=
    fun x hx => hsource (h_src.2.2.2.2.2.2.2.2.2.2.2.2.1 hx)
  have hdom : ∀ u ∈ displayedRoomUses F C γ scaleCoeff R, ∀ (l : Fin m),
      u.backgroundNode = some l → ∀ hleaf : u.label.1.val = m,
      Kc ⊆ ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label hleaf)).domain := by
    intro u hu l hl hleaf x hx
    have hh := displayedTerminalUsesDomain_subset_of_mem F C γ scaleCoeff scaleRep hu (hKdom hx).2
    simpa only [displayedTerminalUseDomain, hl, dif_pos hleaf] using hh
  let f : PacketDomainUse m × List (ComplexDerivativeSlot (n + k)) → ℝ := fun v =>
    if hu : v.1 ∈ displayedRoomUses F C γ scaleCoeff R then
      match hl : v.1.backgroundNode with
      | none => 1
      | some l =>
          if hleaf : v.1.label.1.val = m then
            (ordinaryCoefficient_jet_bounded (k := k)
              ((C.backgroundAtlas l).coefficient v.1.sign (castLeaf v.1.label hleaf))
              hKc (hdom v.1 hu l hl hleaf) v.2).choose
          else 1
    else 1
  let J := (displayedRoomUses F C γ scaleCoeff R).toFinset ×ˢ Q.derivatives
  let D := 1 + ∑ v ∈ J, max 1 (f v)
  have hn : ∀ v, 0 ≤ max 1 (f v) := fun v => zero_le_one.trans (le_max_left _ _)
  have hD : 1 ≤ D := by dsimp [D]; linarith [Finset.sum_nonneg fun v (_ : v ∈ J) => hn v]
  refine ⟨D, hD, ?_⟩
  intro u hu l hl hleaf word hw x hx v hv
  have hvQ := Q.derivatives_sublist word hw v hv
  have hmem : (u, v) ∈ J := Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hu, hvQ⟩
  have hle : f (u, v) ≤ D := by
    have hsum := Finset.single_le_sum (fun w (_ : w ∈ J) => hn w) hmem
    have hmax := le_max_right (1 : ℝ) (f (u, v))
    dsimp [D]
    linarith
  have hbound := (ordinaryCoefficient_jet_bounded (k := k)
    ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label hleaf))
      hKc (hdom u hu l hl hleaf) v).choose_spec x (hQK hx)
  apply hbound.trans
  convert hle using 1
  dsimp [f]
  rw [dif_pos hu]
  split
  · rename_i he
    rw [hl] at he
    cases he
  · rename_i l' he
    have hll : l' = l := Option.some.inj (he.symm.trans hl)
    subst l'
    simp only [dif_pos hleaf]

end Hilbert16.ExponentialMonomial
