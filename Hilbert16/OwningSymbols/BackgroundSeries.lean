import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundDemandShape
import Hilbert16.OwningSymbols.Pending.BackgroundDemandSpec
import Hilbert16.OwningSymbols.Pending.BackgroundEvalWeaken
import Hilbert16.OwningSymbols.Pending.BackgroundGrowth
import Hilbert16.OwningSymbols.Pending.BackgroundItemFits
import Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds
import Hilbert16.OwningSymbols.Pending.BackgroundTransitions
import Hilbert16.OwningSymbols.Pending.LeafRoomMono
import Hilbert16.OwningSymbols.Pending.LeafRoomSpec
import Hilbert16.OwningSymbols.Pending.OpenBackgroundDemandFloor
import Hilbert16.OwningSymbols.Pending.RestrictedAtlasFormula
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The band series of a current background

At band `i` with `i + 1 < m`, the current background `b_l` of node `l` expands in
powers `W_i^a` with coefficients the background children `β^l_a`, tails at band
`i + 1`. Source: 03-separation.tex:62–76; 04-calculus.tex:141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

/-- The band after `i`. -/
abbrev nextBand : Fin m := ⟨i.val + 1, hi⟩

/-- The background child `β^l_a` with its tail. -/
def backgroundCoef (l : Fin m) (a : ℝ) : CoefTail C D (nextBand i hi) (childPrefix i a) :=
  ⟨_, IndependentDerivatives.backgroundReachableTailCoreOf C D l (nextBand i hi) (childPrefix i a),
    (IndependentDerivatives.backgroundTailCoreOf_spec C D l (nextBand i hi) (childPrefix i a)).2⟩

open Classical in
/-- The band-`i` series of the background of node `l`; outside the children of both
signs the coefficient is the zero tail. -/
def backgroundSeries (l : Fin m) : TailSeries C D i hi where
  support := (C.backgroundAtlas l).tree.children true i 0 ∪
    (C.backgroundAtlas l).tree.children false i 0
  left_finite := fun M => by
    rw [Set.union_inter_distrib_right]
    exact ((C.backgroundAtlas l).tree.children_left_finite true i 0 M).union
      ((C.backgroundAtlas l).tree.children_left_finite false i 0 M)
  nonneg := fun a ha => ha.elim (C.background_nonnegative_children l true i a)
    (C.background_nonnegative_children l false i a)
  coef := fun a => if a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪
      (C.backgroundAtlas l).tree.children false i 0 then backgroundCoef C D i hi l a
    else CoefTail.zero C D _ _
  absent_value := by
    intro a ha sign r x hx
    revert r
    rw [if_neg ha]
    intro r _
    rfl
  absent_array := by
    intro a ha
    rw [if_neg ha]
    exact CoefTail.zero_array C D _ _

end

end Hilbert16.OwningSymbols
