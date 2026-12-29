import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Tools.PassiveTerminalExtraction
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Pending.StableExtractedRetest
/-! # Terminal arrays along a passive retest

A passive retest has the ordinary projection and zero ordinary increments.
Its transport of an array then keeps the retained coefficients and has no
other ones. The arrays of layers and stable blocks are transported this way.
Source: `03-separation.tex:113–118`, `04-calculus.tex:1089–1133`, `07-regular.tex:643–679`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.CleanRoom.PrimitiveProjection

section Arrays

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}
  {C : RealFlagCoordinates F n b}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- The transport of an array along a passive retest gives the terminal
comparison. Source: `04-calculus.tex:1089–1133`. -/
theorem terminal_of_passive_transport {T : Type} (R : RetestCoordinates C D)
    (node : R.oldNode = S.oldNode) (projection : R.ordinary = ordinary S)
    (zero : ∀ j sign ν, ((R.increment j).tree.array sign).coeff ν = 0)
    {old : PacketCore (FlagLift F) F n b} {new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (arrays : ∀ sign, retestTransport R sign (old.tree.array sign) = new.tree.array sign) :
    Terminal S old.toPacketAtlas new.toPacketAtlas := by
  refine terminal_of_passive_extraction (c := ()) (c' := ()) (retestTaylor R old.tree.array)
    ?_ ?_ projection (fun sign j ν => zero j sign ν) fun sign ν => ?_
  · intro γ i
    rw [← node]
    exact R.exponent_coordinates γ i
  · intro γ j outside
    exact R.exponent_zero_elsewhere γ j (by rw [node]; exact outside)
  · rw [retestTaylor_apply_germ, arrays]

variable {T : Type} {new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}

end Arrays

section Layer

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}
  {K : ScalarKernel a} {spec : LayerSpec} {C : LayerCertificate K spec}
  {rect : LayerRectification spec} {norm : LayerFormalNormalization rect}
  {size : LayerLibrarySize norm} {Φ : LayerComplexPassage size}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {A : PrimitiveFlagMap (.layer spec C) D} {A' : PrimitiveFlagMap (.layer spec C) D'}

/-- The terminal coefficients of the layer arrays agree along a passive retest.
Source: `07-regular.tex:643–679`, `04-calculus.tex:1089–1133`. -/
theorem layer_terminal_retest (X : LayerChargeDescription Φ) (fit : size.Compatible C)
    (R : PrimitiveRetest A A') (node : R.oldNode = S.oldNode) (projection : R.ordinary = ordinary S)
    (zero : ∀ j sign ν, ((R.increment j).tree.array sign).coeff ν = 0) (word : List (Fin a)) :
    Terminal S (layerCore X C fit A word).toPacketAtlas (layerCore X C fit A' word).toPacketAtlas :=
  terminal_of_passive_transport R.toRetestCoordinates node projection zero
    fun sign => layerExtracted_retest X C fit R word sign

end Layer

section Stable

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}
  {K : ScalarKernel a} {spec : StableSpec} {C : StableCertificate K spec}
  {norm : StableFormalNormalization spec}
  {size : StableLibrarySize norm} {Φ : StableComplexPassage size}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {A : PrimitiveFlagMap (.stable spec C) D} {A' : PrimitiveFlagMap (.stable spec C) D'}

/-- The terminal coefficients of the stable arrays agree along a passive retest.
Source: `07-regular.tex:643–679`, `04-calculus.tex:1089–1133`. -/
theorem stable_terminal_retest (X : StableChargeDescription Φ) (fit : size.Compatible C)
    (R : PrimitiveRetest A A') (node : R.oldNode = S.oldNode) (projection : R.ordinary = ordinary S)
    (zero : ∀ j sign ν, ((R.increment j).tree.array sign).coeff ν = 0) (word : List (Fin a)) :
    Terminal S (stableCore X C fit A word).toPacketAtlas (stableCore X C fit A' word).toPacketAtlas :=
  terminal_of_passive_transport R.toRetestCoordinates node projection zero
    fun sign => stableExtracted_retest X C fit R word sign

end Stable

end Hilbert16.CleanRoom.Refinement
