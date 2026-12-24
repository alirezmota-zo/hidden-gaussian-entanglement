import LeanChecker
open Lean

#eval do
  for m in ["Links", "Marginals", "Extremes", "ShiftCycle", "CycleFactor", "RingEntropy", "Skew", "TiltGap", "Repeat", "Blind", "Network", "Mix", "Spectra", "Marker", "Connected", "Result", "Thermal", "SpectralIntegral", "Shifted", "VonGap", "WalkMoments", "LogTail", "EntropyBound", "Balanced", "Ceiling", "Sharpness", "HiddenEntanglement", "CactusOrbit", "CactusAMGM", "CactusDetExpansion", "CactusAcyclic", "CactusForestDet", "CactusRotationInvariance", "CactusDetMin"] do
    IO.println s!"Replaying {m}"
    replayFromImports m.toName
  IO.println "All 34 modules passed LeanChecker.replayFromImports."
