module ParseFormula

open FSharp.Text.Lexing
open System
open System.Text
open ProofSyntax
open FormulaParser

let parseFormula (s : string) : Formula option=
    try
        let lexbuf = LexBuffer<char>.FromString s
        let res = FormulaParser.Formula FormulaLexer.Token lexbuf
        Some res
    with
    | _ -> None
