/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   Signed checker entry with the `assumption` role read as a premise. The limits are those of
   `SignedBundleNativeV6Main`. -/
import AssumptionSignedCore
import NativeLimits

def main (args : List String) : IO UInt32 :=
  FangSignedAssumption.mainWithLimits Fang.NativeLimits.formulaDepthLimit Fang.NativeLimits.namingThreshold
    Fang.NativeLimits.certificateLimit args
