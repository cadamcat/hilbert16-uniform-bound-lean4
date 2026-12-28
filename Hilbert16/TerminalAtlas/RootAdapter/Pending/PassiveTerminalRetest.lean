import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.TerminalArrayDescent
import Hilbert16.CleanRoom.Tools.PassiveTerminalExtraction
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedDescent
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.Pending.StableExtractedRetest
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Terminal arrays along a passive retest

A passive retest has the ordinary projection and zero ordinary increments.
Its transport of an array then keeps the retained coefficients and has no
other ones. The arrays of layers and stable blocks are transported this way.
Source: `03-separation.tex:113–118`, `04-calculus.tex:1089–1133`, `07-regular.tex:643–679`. -/

set_option autoImplicit false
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

/-- At a passive retest the table entry is forced by the terminal
comparison on the old and new packets. This compares the two arrays
without identifying the chart extension which realizes the entry.
Source: `04-calculus.tex:1107–1117,1121–1135`, `11-counting.tex:881–894`. -/
theorem _root_.Hilbert16.CleanRoom.PrimitiveProjection.table_entry_of_passive_terminal
    {a : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D}
    {table : PrimitiveTable model} {word : List (Fin a)}
    {old : PacketCore (FlagLift F) F n b}
    (valid : table.Valid) (oldArray : old.tree.array = table m n k F b C input word)
    (R : PrimitiveRetest input replay) (node : R.oldNode = S.oldNode)
    (ordinaryRead : R.ordinary = ordinary S) (zero : ∀ j sign ν, ((R.increment j).tree.array sign).coeff ν = 0)
    (terminal : Terminal S old.toPacketAtlas new.toPacketAtlas) :
    new.tree.array = table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word := by
  obtain ⟨E, V, opened, covered, packets⟩ :=
    valid.1 S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word
  obtain ⟨Q, array, _, _, _⟩ := packets E ⟨le_rfl, Subset.rfl, fun _ _ => rfl⟩ V opened Subset.rfl covered
  obtain ⟨X, c, c', op, insertion, projection, increments, germs⟩ :=
    valid.2 m n k S.scaleCount S.ordinaryCount S.freeCount F S.signature b S.flag.ordinaryLimit C D input replay R word
  have interprets {source : PairedArray m n b} (same : old.tree.array = source)
      (T : TaylorRetest
        (c := ({context := c', dimension := S.ordinaryCount, point := S.flag.ordinaryLimit} : Retest.OrdinaryChart X))
        (m' := S.scaleCount) (pairedArrayInChart c source))
      (ins : T.insertion = R.insertion) (ord : T.ordinary.toFun = R.ordinary)
      (inc : ∀ sign j ν, ((T.increment sign j).coeff ν).germ = ((R.increment j).tree.array sign).coeff ν)
      (read : ∀ sign ν, (T.apply sign ν).germ =
        ((table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word) sign).coeff ν) :
      Terminal S old.toPacketAtlas Q.core.toPacketAtlas := by
    subst source
    refine terminal_of_passive_extraction T
      (fun γ i => by rw [ins, ← node]; exact R.exponent_coordinates γ i)
      (fun γ j hj => by rw [ins]; exact R.exponent_zero_elsewhere γ j (node.symm ▸ hj))
      (ord.trans ordinaryRead) (fun sign j ν => (inc sign j ν).trans (zero j sign ν)) ?_
    intro sign exponent
    simpa only [array] using (read sign exponent)
  have terminalQ := interprets oldArray op insertion projection increments germs
  exact (terminal.array_unique terminalQ).trans array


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

#print axioms terminal_of_passive_transport
#print axioms Hilbert16.CleanRoom.PrimitiveProjection.table_entry_of_passive_terminal
#print axioms layer_terminal_retest
#print axioms stable_terminal_retest

end Hilbert16.CleanRoom.Refinement
