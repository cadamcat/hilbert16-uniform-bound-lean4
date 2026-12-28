import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandRootTransport
/-! # Reusing band estimates with new coefficient tails -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols

open private graftedBandAtlas graftedPacketAtlas graftedPacketTree graftedRaw graftedChildren
  from Hilbert16.OwningSymbols.Pending.BandAtlas

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
    {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}

/-- Fix the grafted atlas itself when retaining its coefficient tails. -/
def graftBand (BD : BandData C D i hi π root) : BandAtlas BD := graftedBandAtlas BD

/-- At the immediate child level an in-child label is the child's root. -/
theorem inChild_next_eq {a : ℝ} {α : PacketLabel m}
    (ha : InChild i π a α) (hα : α.1.val ≤ i.val + 1) :
    α = PacketLabel.child i π a := by
  rcases α with ⟨⟨v, hv⟩, β⟩
  change v ≤ i.val + 1 at hα
  obtain ⟨hlt, hpre, hcoord⟩ := ha
  change i.val < v at hlt
  have he : v = i.val + 1 := by omega
  subst v
  have hβ : β = Fin.snoc π a := by
    funext l
    refine Fin.lastCases ?_ (fun q => ?_) l
    · rw [Fin.snoc_last]
      have hidx : (Fin.last i.val : Fin (i.val + 1)) = ⟨i.val, hlt⟩ := Fin.ext rfl
      exact (congrArg β hidx).trans hcoord
    · rw [Fin.snoc_castSucc]
      have hidx : (q.castSucc : Fin (i.val + 1)) =
          ⟨q.val, lt_trans q.isLt hlt⟩ := Fin.ext rfl
      exact (congrArg β hidx).trans (hpre q)
  rw [hβ]
  rfl

/-- Through the immediate child level the graft only reads the coefficient
functions, independently of the later tail atlases. -/
theorem graftBand_raw_eq (BD₀ BD₁ : BandData C D i hi π root)
    (hf : BD₁.coefficient = BD₀.coefficient) (sign : Bool) (α : PacketLabel m)
    (hα : α.1.val ≤ i.val + 1) :
    (graftBand BD₁).atlas.raw sign α = (graftBand BD₀).atlas.raw sign α := by
  classical
  by_cases hr : α = ⟨i.castSucc, π⟩
  · subst α
    exact ((graftBand BD₁).root_eq sign).trans ((graftBand BD₀).root_eq sign).symm
  · by_cases hc : ∃ a, InChild i π a α
    · obtain ⟨a, ha⟩ := hc
      rw [(graftBand BD₁).child_raw sign a α ha,
        (graftBand BD₀).child_raw sign a α ha, inChild_next_eq ha hα]
      change (BD₁.tail a).atlas.raw sign ⟨(⟨i.val + 1, hi⟩ : Fin m).castSucc, Fin.snoc π a⟩ =
        (BD₀.tail a).atlas.raw sign ⟨(⟨i.val + 1, hi⟩ : Fin m).castSucc, Fin.snoc π a⟩
      rw [(BD₁.tail a).root_eq sign, (BD₀.tail a).root_eq sign, hf]
    · change graftedRaw BD₁ sign α = graftedRaw BD₀ sign α
      simp only [graftedRaw, if_neg hr, dif_neg hc]

/-- At the owning band the grafted child sets only read the band child sets. -/
theorem graftBand_children_eq (BD₀ BD₁ : BandData C D i hi π root)
    (hc : BD₁.children = BD₀.children) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hj : j = i) :
    (graftBand BD₁).atlas.tree.children sign j α =
      (graftBand BD₀).atlas.tree.children sign j α := by
  classical
  subst j
  have hn : ¬ ∃ a, InChild i π a (⟨i.castSucc, α⟩ : PacketLabel m) := by
    rintro ⟨a, h⟩
    exact Nat.lt_irrefl i.val h.choose
  change graftedChildren BD₁ sign i α = graftedChildren BD₀ sign i α
  simp only [graftedChildren, lt_self_iff_false, ↓reduceDIte, dif_neg hn, hc]

/-- Replace later coefficient tails while preserving the functions and
children seen by the estimates of the current band. -/
def graftBand_estimates (BD₀ BD₁ : BandData C D i hi π root)
    (hf : BD₁.coefficient = BD₀.coefficient) (hc : BD₁.children = BD₀.children)
    (Q : BandRootEstimates (graftBand BD₀)) : BandRootEstimates (graftBand BD₁) :=
  bandRootEstimatesTransport Q (graftBand_raw_eq BD₀ BD₁ hf)
    (graftBand_children_eq BD₀ BD₁ hc)

end Hilbert16.RetestCompatibility.DerivativePassive
