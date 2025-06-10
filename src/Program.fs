open WriteProofGenerationStatistics
open WriteTimeStatisticsForCNFandTruthTable
open MainTUI

[<EntryPoint>]
let main argv =
   match argv.Length with
   | 0 ->
      runMainTUI() |> ignore
      0
   | 1 ->
      match argv[0] with
      | "RunStatistics" ->
         WriteStatisticsForValidSeqeuntsSize 40 2
         WriteStatisticsForValidSeqeuntsPreds 11 18
         WriteCounterModelsStatisticsSize 40 2
         WriteCounterModelsStatisticsPreds 10 20
         writeTimeStatisticsTTvsCNFSize 100 5
         writeTimeStatisticsTTvsCNFPreds 35 13
         0
      | "RunBoxProverTests" ->
         WriteBoxProverProof.writeBoxProverProof()
         0
      | _ -> -1
   | _ -> -1